module
public import DCH.Unified.Merger.SpineFront.OwnerRead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath Extract
open FingerTree24Mut (Step)
def src (i : Port) : Port := ⟨i.val - 10,by omega⟩
def fetch : List Port → Step 124 10
  | [] => .skip
  | j::js => .seq (fetch js) (.ifEq (src j) 0 (.clear j) (.read (src j) 5 j))

variable {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {a : Anchors} {lo hi : Loc} {b : Bool} {s : State} {js : List Port}

theorem fetch_exec (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (sp : Split s.heap h f) (zero : s.reg 0 = .nil) (sub : js ⊆ slots) (nd : js.Nodup)
    (input : ∀ j ∈ raw, OwnerInput x (s.reg j)) :
    ∃ t, (fetch js).exec s = some t ∧ t.heap = s.heap ∧
      (∀ i ∉ js, t.reg i = s.reg i) ∧ ∀ j ∈ js, OwnerHeader x (s.reg (src j)) (t.reg j) := by
  induction js with
  | nil => exact ⟨s,rfl,rfl,by simp⟩
  | cons j js ih =>
    have tail : js ⊆ slots := fun _ m => sub (.tail _ m)
    obtain ⟨v,run,hp,keep,loaded⟩ := ih tail (List.nodup_cons.mp nd).2
    have m : src j ∈ raw := (show ∀ k ∈ slots, src k ∈ raw by decide) _ (sub List.mem_cons_self)
    have nil := (keep 0 (fun hit => (show (0:Port) ∉ slots by decide) (tail hit))).trans zero
    have eq := keep (src j) (fun hit => (show ∀ k ∈ raw, k ∉ slots by decide) _ m (tail hit))
    have next : ∃ w, (Step.ifEq (src j) 0 (.clear j) (.read (src j) 5 j)).exec v =
        some (v.put j w) ∧ OwnerHeader x (s.reg (src j)) w := by
      rcases input _ m with e|⟨o,mo,ptr⟩
      · exact ⟨.nil,by simp [Step.exec,eq,nil,e],.inl ⟨e,rfl⟩⟩
      obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mo
      obtain ⟨_,rd,_⟩ := viewOwner live mz own
      obtain ⟨q,lk,fields⟩ := ov.read rd
      have tag : q 5 = .ptr z.addr := fields 5 (by decide)
      exact ⟨_,by simp [Step.exec,eq,nil,ptr,hp,sp.read lk,tag],.inr ⟨_,mz,_,own,ptr,rfl⟩⟩
    obtain ⟨w,ev,link⟩ := next
    refine ⟨v.put j w,by rw [fetch,Step.exec,run,Option.bind_some,ev],hp,?_,?_⟩
    · intro i n
      obtain ⟨ne,off⟩ := not_or.mp (mt List.mem_cons.mpr n)
      exact (Function.update_of_ne ne ..).trans (keep i off)
    intro i n
    rcases List.mem_cons.mp n with rfl|m
    · simpa only [Store.put,Function.update_self] using link
    have diff : i ≠ j := fun e => (List.nodup_cons.mp nd).1 (e ▸ m)
    simpa only [Store.put,Function.update_of_ne diff] using loaded i m

def snapshot := Step.seq sample (fetch slots)
def selected (x : Data) (lo pivot hi : Loc) :=
  (damageOwners x lo pivot hi).biUnion (ownerSites x)

structure Snapshot (x : Data) (lo pivot hi : Loc) (root : ℕ) (ws : Port → Word) : Prop where
  top : ws 31 = .ptr root
  node : ws 46 = .ptr pivot.node
  links : ∀ j ∈ slots, OwnerHeader x (ws (src j)) (ws j)
  inputs : ∀ j ∈ slots, ws j = .nil ∨ ∃ i, ws j = .ptr i
  image : ∀ i, Word.ptr i ∈ slots.map ws ↔ i ∈ selected x lo pivot hi

end Crossing

end DCH.Unified.Merger.SpineFront
