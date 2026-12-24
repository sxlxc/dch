module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeTargets
import Mathlib.Tactic

/-! The suspended single-tree representation is unchanged by erasing its unused packet cursor. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open FingerTree24SplitJoin (Rep)
open SplitterFast DisjointCoreCreate
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical
open DisjointCoreTwoPhase (traversal)

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word} {v : Regs}
  {back : Bool} {far credit : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

structure Safe (w : Word) (es : Entries) (p : ℕ) (h : Heap) : Prop where
  head : ∀ i, w = .ptr i → i ∈ h.keys
  flag : ∀ i r, h.lookup i = some r → r 9 = .scalar 0 → w = .ptr i → r 8 = .nil
  reach : Payload.Targets h es

theorem Fresh.safe (a : Fresh w es p h) : Safe w es p h :=
  ⟨a.1.head,a.1.flag,a.1.reach⟩

theorem protected_body {j : Bool} (hdr : Header j w v a h)
    (links : Payload.LocalRow a (snap v j)) (data : Payload.Targets a es) :
    Safe w es p h := by
  refine ⟨?_,?_,wrapped_targets hdr links data⟩
  · obtain ⟨i,rfl,_,rfl⟩ := hdr
    intro k eq
    cases eq
    simp [keys_insert_eq]
  obtain ⟨i,rfl,_,rfl⟩ := hdr
  intro k r lk e eq
  cases eq
  rw [Finmap.lookup_insert] at lk
  obtain rfl := Option.some.inj lk
  cases j <;> norm_num [snap,Splitter.Full.number] at e

theorem changed_head {i : ℕ} {r : Row} {j : Bool}
    (hdr : Header j (.ptr i) v a h) (eq : r = snap v j)
    (sp : Split s.heap h f) (u : Regs) :
    s.heap.lookup i = some r ∧ ∃ g, Split (s.heap.insert i (snap u j)) g f ∧
      Header j (.ptr i) u a g := by
  obtain ⟨k,e,fresh,rfl⟩ := hdr
  cases e
  have rd : (a.insert i (snap v j)).lookup i = some r := eq.symm ▸ Finmap.lookup_insert _
  have new_ := sp.insert (fun n => sp.sep _ (Finmap.mem_of_lookup_eq_some rd) n) (snap u j)
  rw [Finmap.insert_insert] at new_
  exact ⟨sp.read rd,_,new_,_,rfl,fresh,rfl⟩

def eraseSingle := (Step.write (R:=32) (F:=10) 0 8 27).toRoutine 27

theorem single_runs (rep : Wrapped false Single (s.reg 0) es c p h)
    (sp : Split s.heap h f) (nil : s.reg 27 = .nil) :
    ∃ t g, eraseSingle.Runs s t 1 s.size ∧ Split t.heap g f ∧
      Wrapped false Single (t.reg 0) es c p g ∧ Safe (t.reg 0) es p g := by
  obtain ⟨v,a,head,body⟩ := rep
  obtain ⟨i,ptr⟩ := show ∃ i, s.reg 0 = .ptr i from ⟨head.choose,head.choose_spec.1⟩
  have hd : Header false (.ptr i) v a h := ptr ▸ head
  let u := Function.update v 11 Word.nil
  have one : Single u es c p a := by
    obtain ⟨xs,k,m,eq,a,b,d,⟨l,r,act⟩,bill⟩ := body
    exact ⟨xs,k,m,eq,a,b,d,⟨l,r,act.loc,act.left,act.right,act.guard⟩,bill⟩
  obtain ⟨read,g,part,header⟩ := changed_head hd rfl sp u
  let t : Mem := ⟨s.reg,s.heap.insert i (snap u false)⟩
  have set : Function.update (snap v false) 8 (s.reg 27) = snap u false := by
    rw [nil];funext k;fin_cases k <;> rfl
  have run : eraseSingle.Runs s t 1 s.size := (Step.sound _ _
    (by simp [Step.exec,ptr,read,set,t])).1
  have hp : Header false (t.reg 0) u a g := ptr.symm ▸ header
  obtain ⟨local_,targets⟩ := stored_single one (by simp [u])
  exact ⟨t,g,run,part,⟨_,_,hp,one⟩,protected_body hp local_ targets⟩

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
