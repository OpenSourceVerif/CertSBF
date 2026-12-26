open Model.Model
open Yojson.Safe.Util

let integer = function
  | `Int i -> Z.of_int i
  | `Intlit s -> Z.of_string s
  | _ -> failwith "expected integer"

let integers x = List.map integer (to_list x)

let check json =
  let field key = member key json in
  let number key = integer (field key) in
  let v = Option.get (version (number "version")) in
  let prog = bytes (integers (field "program")) in
  let valid = to_bool (field "valid") in
  if accepted v prog <> valid then failwith "verifier disagreement";
  if not valid then 0 else begin
    if not (check_encoding v prog) then failwith "decode or assembly disagreement";
    let optional key = match field key with `Null -> Z.zero | n -> integer n in
    let functions = (match field "functions" with `Null -> [] | l -> to_list l)
      |> List.map (fun entry -> match integers entry with
        | [key; pc] -> key, pc
        | _ -> failwith "invalid function registry") in
    let regions = to_list (field "regions") |> List.map (fun view ->
      match to_list view with
      | [a; off; n; w] -> integer a, (integer off, (integer n, to_bool w))
      | _ -> failwith "invalid region") in
    let fuel = optional "budget" in
    let err, init = initial v prog (optional "base") fuel (optional "r0") (optional "r2")
      (integers (field "input")) regions (number "heap") (number "handler") (number "cost")
      functions (optional "gather") (optional "frob") in
    let compare_numbers label expected actual =
      let show xs = String.concat "," (List.map Z.to_string xs) in
      if not (List.equal Z.equal expected actual) then
        failwith (Printf.sprintf "%s Rust=[%s] model=[%s]" label (show expected) (show actual)) in
    compare_numbers "initialization"
      (match field "init_error" with `Null -> [] | e -> integers e) err;
    match init with None -> 0 | Some (env, start) ->
    let trace = to_list (field "trace") in
    let state = ref start in
    List.iteri (fun step regs ->
      let expected = integers regs and actual = snapshot !state in
      if List.length expected <> 12 then failwith "invalid Rust trace";
      compare_numbers (Printf.sprintf "step %d (r0..r10, pc)" step) expected actual;
      state := advance env !state
    ) trace;
    (* Meter exhaustion and a PC overrun are detected before tracing. *)
    if snapshot !state <> [] then state := advance env !state;
    let expected = match field "error" with
      | `Null -> [Z.zero; number "result"]
      | e -> integers e in
    let compare_result label st =
      match outcome st with
      | None -> failwith (label ^ " did not terminate normally")
      | Some (result, runtime) ->
          compare_numbers label expected result;
          let remaining, calls = counters runtime in
          compare_numbers (label ^ " CU / handler calls")
            [number "cu"; number "calls"] [Z.sub fuel remaining; calls];
          let block id off data =
            let xs = integers data in
            compare_numbers (Printf.sprintf "%s block %d" label id) xs
              (inspect_block runtime (Z.of_int id) off (Z.of_int (List.length xs))) in
          block 3 Z.zero (field "after");
          (match field "copy" with `Null -> () | xs -> block 4 Z.zero xs);
          (match field "heap_after" with `Null -> () | xs -> block 2 Z.zero xs);
          (match field "stack" with `Null -> () | x ->
            block 1 (integer (index 0 x)) (index 1 x));
          let views = to_list (field "views") |> List.map (fun x ->
            integer (index 0 x), (integer (index 1 x), to_bool (index 2 x))) in
          if inspect_views runtime <> views then failwith (label ^ " region disagreement") in
    compare_result "step" !state;
    compare_result "bpf_interp" (execute env fuel start);
    List.length trace
  end

let () =
  let cases = ref 0 and executed = ref 0 and steps = ref 0 and failed = ref 0 in
  (try while true do
    let json = Yojson.Safe.from_string (read_line ()) in
    incr cases;
    try
      let n = check json in
      if n > 0 then incr executed;
      steps := !steps + n
    with exn ->
      incr failed;
      Printf.eprintf "case %d V%d 0x%02x %s: %s\n%!" !cases
        (to_int (member "version" json)) (to_int (index 0 (member "program" json)))
        (to_string (member "name" json))
        (Printexc.to_string exn)
  done with End_of_file -> ());
  Printf.printf "%d cases, %d executed, %d steps, %d failed\n" !cases !executed !steps !failed;
  if !failed <> 0 || !executed = 0 then exit 1
