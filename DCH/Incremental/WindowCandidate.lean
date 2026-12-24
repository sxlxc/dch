module

public import DCH.Incremental.WindowErase
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Return the first payload strictly between two optional scalar
bounds. A successful call also prepares the scalar deletion key.
This search needs only sorted keys, so it can be repeated during
the interval deletion while the surviving adjacency links are stale. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.WindowErase
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine BoundaryMachine NeighborPayload
open FingerTree.ReadCode.Block (Heap)
open scoped Classical
abbrev AddressTree := Columns.TreeMachine.Tree

def bound (o : Option ℝ) : Word := (o.map Word.scalar).getD .nil
def pointsAt (ids : Finset ℕ) (w : Word) := ∃ a∈ids, w=.ptr a

def lowerCmd : Code := .branch (.equal 12 15) (result true) (.seq (load 1 0 4) (decideLess 12 4 true))

theorem lower_test {h ids} (env : Fin 16 → Word) (read : Word → Nbr) (l : Option ℝ)
    (tab : Table h ids (key ∘ read)) (lo : env 12=bound l) (zero : env 15=.nil) :
    Test lowerCmd h env (pointsAt ids) (lower l ∘ read) := by
  apply makeTest (by simp [lowerCmd,decideLess,load,result,Merger.Physical.BridgeCode.set,assign,ReadTest,ReadAtom,Scratch])
  intro s w heap args reg mem
  obtain ⟨a,live,addr⟩ := mem
  obtain ⟨row,rd,x⟩ := tab a live
  have low := (args 12 (by decide)).trans lo
  have nil_ := (args 15 (by decide)).trans zero
  cases l with
  | none =>
    change s.reg 12=.nil at low
    exact ⟨s.put 2 (flag true),by simp [lowerCmd,Script.exec,Comparison.target,low,nil_,result_exec],rfl⟩
  | some px =>
    change s.reg 12=.scalar px at low
    let m := s.put 4 (.scalar (key (read w)))
    have load_ : (load 1 0 4 : Code).exec s=some m := by simp [load,Script.exec,Atom.exec,heap,reg,addr,rd,x,m]
    have mx : m.reg 4=.scalar (key (read w)) := by simp [m,Store.put]
    obtain ev := decideLess_exec m (show m.reg 12=.scalar px from low) mx true
    refine ⟨m.put 2 (flag (decide (px<key (read w)))),?_,rfl⟩
    simpa [lowerCmd,Script.exec,Comparison.target,low,nil_,load_] using ev

def upperCmd : Code := .branch (.equal 3 15) .skip (.seq (load 3 0 6)
  (.branch (.equal 13 15) .skip (.branch (.less 6 13) .skip (assign (.clear 3)))))
def candidate : Routine 16 4 := .seq 0 (search false lowerCmd) (upperCmd.code 0)
def candidateRate := beginSearch.cost+(visit false lowerCmd).cost+upperCmd.cost+8

def Selected (s : Mem) (read : Word → Nbr) (ids : Finset ℕ) : Option Nbr → Prop
  | none => s.reg 3=.nil
  | some v => pointsAt ids (s.reg 3) ∧ read (s.reg 3)=v ∧ s.reg 6=.scalar (key v)

private theorem upper_exec {h ids} (read : Word → Nbr) (r : Option ℝ) (s : Mem) (tab : Table h ids (key ∘ read))
    (heap : s.heap=h) (hi : s.reg 13=bound r) (zero : s.reg 15=.nil) (opt : Option Word)
    (data : ∀ w∈opt,pointsAt ids w) (word : s.reg 3=opt.getD .nil) :
    ∃ u,upperCmd.exec s=some u ∧ u.heap=h ∧ Selected u read ids ((opt.map read).filter (upper r)) := by
  cases opt with
  | none =>
    change s.reg 3=.nil at word
    exact ⟨s,by simp [upperCmd,Script.exec,Comparison.target,word,zero],heap,word⟩
  | some w =>
    change s.reg 3=w at word
    obtain ⟨a,mem,eq⟩ := data w rfl
    obtain ⟨row,rd,x⟩ := tab a mem
    let m := s.put 6 (.scalar (key (read w)))
    have ev : (load 3 0 6 : Code).exec s=some m := by simp [load,Script.exec,Atom.exec,heap,word,eq,rd,x,m]
    have val : m.reg 6=.scalar (key (read w)) := by simp [m,Store.put]
    have live : s.reg 3≠.nil := by rw [word,eq];simp
    have good : Selected m read ids (some (read w)) := ⟨⟨a,mem,word.trans eq⟩,congrArg read word,val⟩
    cases r with
    | none =>
      change s.reg 13=.nil at hi
      exact ⟨m,by simp [upperCmd,Script.exec,Comparison.target,live,zero,ev,m,Store.put,hi],heap,good⟩
    | some y =>
      change s.reg 13=.scalar y at hi
      by_cases lt : key (read w)<y
      · exact ⟨m,by simp [upperCmd,Script.exec,Comparison.target,zero,live,ev,m,Store.put,hi,lt],heap,
          by simpa [Option.filter,upper,lt] using good⟩
      · exact ⟨m.put 3 .nil,by simp [upperCmd,Script.exec,Comparison.target,zero,live,ev,m,Store.put,hi,lt,assign,Atom.exec,Assignment.eval],
          heap,by simp [Option.filter,Selected,upper,lt,Store.put]⟩

theorem candidate_runs {h ids} (read : Word → Nbr) (t : AddressTree) (s : Mem)
    (idx : Index (key ∘ read) ids h t) (heap : s.heap=h) (l r : Option ℝ) (lo : s.reg 12=bound l)
    (hi : s.reg 13=bound r) (zero : s.reg 15=.nil) (ptr : s.reg 0=root t) :
    ∃ u,candidate.Runs s u (candidateRate*(t.depth+1)) s.size ∧ u.heap=h ∧ Selected u read ids (first l r (contents read t)) := by
  obtain ⟨b,down,bh,result_,keep⟩ := search_runs (lower_test s.reg read l idx.table lo zero) zero false t s heap
    (fun _ _ => rfl) idx.stored idx.references ptr
  let opt := pick false (lower l ∘ read) t
  have data : ∀ w∈opt,pointsAt ids w := by
    intro w within
    obtain ⟨v,mem,rfl⟩ := MutableQueries.pick_member t (Option.mem_def.mp within)
    exact All_def.mp idx.references v mem
  obtain ⟨u,ev,mem,sel⟩ := upper_exec read r b idx.table bh ((keep 13 (by decide)).trans hi)
    ((keep 15 (by decide)).trans zero) opt data result_
  have result := pick_spec false read (lower l) t
  have sz : b.size=s.size := congrArg (fun h => h.keys.card) (bh.trans heap.symm)
  have run := Routine.seq_runs 0 down (upperCmd.sound 0 ev).1
  exact ⟨u,run.mono (by unfold candidateRate;nlinarith [Nat.zero_le ((beginSearch.cost+upperCmd.cost+6)*t.depth)])
    (by simp [sz]),mem,by simpa only [first,←result] using sel⟩

end DCH.Incremental.WindowErase
