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
    let functions = field "functions" |> to_list |> List.map (fun entry ->
      match integers entry with
      | [key; pc] -> key, pc
      | _ -> failwith "invalid function registry") in
    let base = number "base" and key = number "gather" and fuel = number "budget" in
    let start = initial v fuel (number "r0") (number "r2") (integers (field "input")) functions in
    let trace = to_list (field "trace") in
    let state = ref start in
    List.iteri (fun step regs ->
      let expected = integers regs and actual = snapshot !state in
      if List.length expected <> 12 then failwith "invalid Rust trace";
      if List.length actual <> 12 then failwith (Printf.sprintf "early stop at step %d" step);
      List.iteri (fun r x ->
        let y = List.nth actual r in
        if not (Z.equal x y) then
          failwith (Printf.sprintf "step %d r%d (r11 = pc) Rust=%s model=%s"
                      step r (Z.to_string x) (Z.to_string y))) expected;
      state := advance prog base key !state
    ) trace;
    let expected = match field "error" with
      | `Null -> number "result"
      | _ -> Z.minus_one in
    let compare_result label st =
      match outcome st with
      | Some n when Z.equal n expected -> ()
      | Some n -> failwith (Printf.sprintf "%s Rust=%s model=%s" label
                              (Z.to_string expected) (Z.to_string n))
      | None -> failwith (label ^ " did not terminate normally") in
    compare_result "step" !state;
    compare_result "bpf_interp" (execute prog base key fuel start);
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
