module

public import DCH.Merger.Machine.BridgeScript
public import DCH.Machine.RegisterBank

/-! Preserve a request iterator's registers across a native bridge call.
The second fixed register bank stores the caller's values. Heap writes
from the call remain visible to later iterations. -/

@[expose] public section
namespace DCH.Merger.Physical.BridgeCode.Caller
open PointerMachine

def source (up : Bool) (i : Fin n) : Fin (n+n) := if up then Fin.castAdd n i else Fin.natAdd n i
def dest (up : Bool) (i : Fin n) : Fin (n+n) := source (!up) i

def copy (up : Bool) (is : List (Fin n)) : Script (n+n) f :=
  ops (is.map fun i => .assignment (.copy (source up i) (dest up i)))

private def image_ (up : Bool) (src dst : Fin n→Word) (h : Finmap (fun _ : ℕ => Fin f→Word)) : Store (n+n) f :=
  if up then (⟨src,h⟩ : Store n f).extend dst else (⟨dst,h⟩ : Store n f).extend src

private theorem get_source (up : Bool) (src dst : Fin n→Word) (h : Finmap (fun _ : ℕ => Fin f→Word)) (i : Fin n) :
    (image_ up src dst h).reg (source up i)=src i := by
  cases up
  · exact Fin.addCases_right (motive:=fun _ => Word) (left:=dst) (right:=src) i
  · exact Fin.addCases_left (motive:=fun _ => Word) (left:=src) (right:=dst) i

private theorem put_dest (up : Bool) (src dst : Fin n→Word) (h : Finmap (fun _ : ℕ => Fin f→Word)) (i : Fin n) :
    (image_ up src dst h).put (dest up i) (src i)=image_ up src (Function.update dst i (src i)) h := by
  have apart (j k : Fin n) : Fin.castAdd n j ≠ Fin.natAdd n k := by intro eq;have z := congrArg Fin.val eq;simp only [Fin.val_castAdd,Fin.val_natAdd] at z;omega
  cases up <;>
    simp only [dest,source,image_,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,Store.put,Store.extend,Store.mk.injEq,and_true]
  all_goals
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    all_goals
      by_cases same : a=i <;> simp only [Fin.addCases_left,Fin.addCases_right,Function.update_apply,Fin.castAdd_inj,Fin.natAdd_inj,apart,fun j k => Ne.symm (apart j k),same,ite_false,ite_true]

private def merged (is : List (Fin n)) (src dst : Fin n→Word) (i : Fin n) := if i∈is then src i else dst i

private theorem copy_list (up : Bool) (is : List (Fin n)) (src dst : Fin n→Word) (h : Finmap (fun _ : ℕ => Fin f→Word)) :
    (copy up is).exec (image_ up src dst h)=some (image_ up src (merged is src dst) h) := by
  induction is generalizing dst with
  | nil => rfl
  | cons i is ih =>
    have first : (assign (.copy (source up i) (dest up i)) : Script (n+n) f).exec (image_ up src dst h)=
        some (image_ up src (Function.update dst i (src i)) h) := by
      simp [assign,Script.exec,Atom.exec,Assignment.eval,get_source,put_dest]
    change (Script.seq (assign (.copy (source up i) (dest up i))) (copy up is)).exec _=_
    rw [Script.exec,first,Option.bind_some,ih]
    congr 2;funext j;by_cases head : j=i <;> by_cases tail_ : j∈is <;> simp_all [merged,Function.update]

/-- Save just the listed input registers across an unmodified machine call. -/
def parkCall (P : Routine n f) (r : Fin n) (is : List (Fin n)) : Routine (n+n) f :=
  .seq (Fin.castAdd n r) ((copy true is).code (Fin.castAdd n r)) (P.bank n)

theorem park_run (P : Routine n f) (r : Fin n) (is : List (Fin n)) {s t : Store n f}
    (extra : Fin n→Word) {k p} (run : P.Runs s t k p) :
    ∃ saved,(parkCall P r is).Runs (s.extend extra) (t.extend saved) ((copy true is : Script (n+n) f).cost+1+k) p ∧
      ∀ i∈is,saved i=s.reg i := by
  let saved := merged is s.reg extra
  have cp : (copy true is).exec (s.extend extra)=some (s.extend saved) := copy_list true is s.reg extra s.heap
  exact ⟨saved,(Routine.seq_runs (Fin.castAdd n r) (Script.sound _ (Fin.castAdd n r) cp).1 (P.bank_runs saved run)).mono
    le_rfl (by change max s.size p≤p;exact max_le run.input_size le_rfl),fun i m => ite_eq_left m⟩

def all_ (up : Bool) (n f : ℕ) : Script (n+n) f := copy up (List.finRange n)

private theorem all_exec (up : Bool) (src dst : Fin n→Word) (h : Finmap (fun _ : ℕ => Fin f→Word)) :
    (all_ up n f).exec (image_ up src dst h)=some (image_ up src src h) := by
  have eq : merged (List.finRange n) src dst=src := by funext i;simp [merged]
  simpa only [all_,eq] using copy_list up (List.finRange n) src dst h

def scopedCall (P : Routine n f) (r : Fin n) : Routine (n+n) f :=
  .seq (Fin.castAdd n r) ((all_ true n f).code (Fin.castAdd n r)) <|
    .seq (Fin.castAdd n r) (P.bank n) ((all_ false n f).code (Fin.castAdd n r))

def allowance (n f : ℕ) := (all_ true n f).cost+(all_ false n f).cost+2

theorem scoped_run (P : Routine n f) (r : Fin n) {s t : Store n f} (extra : Fin n→Word) {k p} (run : P.Runs s t k p) :
    (scopedCall P r).Runs (s.extend extra) ((⟨s.reg,t.heap⟩ : Store n f).extend s.reg) (allowance n f+k) p := by
  have save : (all_ true n f).exec (s.extend extra)=some (s.extend s.reg) := all_exec true s.reg extra s.heap
  have restore : (all_ false n f).exec (t.extend s.reg)=some ((⟨s.reg,t.heap⟩ : Store n f).extend s.reg) := all_exec false s.reg t.reg t.heap
  have go := Routine.seq_runs (Fin.castAdd n r) (Script.sound _ (Fin.castAdd n r) save).1
    (Routine.seq_runs (Fin.castAdd n r) (P.bank_runs s.reg run) (Script.sound _ (Fin.castAdd n r) restore).1)
  have low := run.input_size
  have high := run.output_size
  exact go.mono (by dsimp [allowance];omega) (by change max s.size (max p t.size)≤p;omega)

/-- Preserve the complete calling convention except for a designated
return register, which is copied back along with the saved registers. -/
def returnCall (P : Routine n f) (r out : Fin n) : Routine (n+n) f :=
  .seq (Fin.castAdd n r) ((all_ true n f).code (Fin.castAdd n r)) <|
    .seq (Fin.castAdd n r) (P.bank n) <|
      .seq (Fin.castAdd n r) ((copy true [out]).code (Fin.castAdd n r)) ((all_ false n f).code (Fin.castAdd n r))

def returnCost (n f : ℕ) (out : Fin n) := allowance n f+(copy true [out] : Script (n+n) f).cost+1

theorem return_run (P : Routine n f) (r out : Fin n) {s t : Store n f} (extra : Fin n→Word) {k p} (run : P.Runs s t k p) :
    let result := Function.update s.reg out (t.reg out)
    (returnCall P r out).Runs (s.extend extra) ((⟨result,t.heap⟩ : Store n f).extend result) (returnCost n f out+k) p := by
  let result := Function.update s.reg out (t.reg out)
  have eq : merged [out] t.reg s.reg=result := by funext i;by_cases h : i=out <;> simp [merged,result,h]
  have save : (all_ true n f).exec (s.extend extra)=some (s.extend s.reg) := all_exec true s.reg extra s.heap
  have one : (copy true [out]).exec (t.extend s.reg)=some (t.extend result) := by simpa only [eq,image_,ite_true] using copy_list true [out] t.reg s.reg t.heap
  have restore : (all_ false n f).exec (t.extend result)=some ((⟨result,t.heap⟩ : Store n f).extend result) := all_exec false result t.reg t.heap
  let rr := Fin.castAdd n r
  have go := Routine.seq_runs rr (Script.sound _ rr save).1 (Routine.seq_runs rr (P.bank_runs s.reg run)
    (Routine.seq_runs rr (Script.sound _ rr one).1 (Script.sound _ rr restore).1))
  have low := run.input_size
  have high := run.output_size
  exact go.mono (by dsimp [returnCost,allowance];omega) (by change max s.size (max p (max t.size t.size))≤p;omega)

/-- Keep a fixed list of outputs from the callee. The certificate
publication returns the born and retired queue heads together. -/
def returnMany (P : Routine n f) (r : Fin n) (outs : List (Fin n)) : Routine (n+n) f :=
  .seq (Fin.castAdd n r) ((all_ true n f).code (Fin.castAdd n r)) <|
    .seq (Fin.castAdd n r) (P.bank n) <|
      .seq (Fin.castAdd n r) ((copy true outs).code (Fin.castAdd n r)) ((all_ false n f).code (Fin.castAdd n r))

def manyCost (n f : ℕ) (outs : List (Fin n)) := allowance n f+(copy true outs : Script (n+n) f).cost+1

def outputs (outs : List (Fin n)) (s t : Store n f) : Store n f :=
  ⟨fun i => if i∈outs then t.reg i else s.reg i,t.heap⟩

theorem many_run (P : Routine n f) (r : Fin n) (outs : List (Fin n)) {s t : Store n f}
    (extra : Fin n→Word) {k p} (run : P.Runs s t k p) :
    let result := outputs outs s t
    (returnMany P r outs).Runs (s.extend extra) (result.extend result.reg) (manyCost n f outs+k) p := by
  let result := outputs outs s t
  have save : (all_ true n f).exec (s.extend extra)=some (s.extend s.reg) := all_exec true s.reg extra s.heap
  have copy_ : (copy true outs).exec (t.extend s.reg)=some (t.extend result.reg) :=
    copy_list true outs t.reg s.reg t.heap
  have restore : (all_ false n f).exec (t.extend result.reg)=some (result.extend result.reg) :=
    all_exec false result.reg t.reg t.heap
  let rr := Fin.castAdd n r
  have go := Routine.seq_runs rr (Script.sound _ rr save).1 (Routine.seq_runs rr (P.bank_runs s.reg run)
    (Routine.seq_runs rr (Script.sound _ rr copy_).1 (Script.sound _ rr restore).1))
  have low := run.input_size
  have high := run.output_size
  exact go.mono (by dsimp [manyCost,allowance];omega)
    (by change max s.size (max p (max t.size t.size))≤p;omega)

end DCH.Merger.Physical.BridgeCode.Caller
