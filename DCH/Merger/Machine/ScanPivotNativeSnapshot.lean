module

public import DCH.Merger.Machine.ScanPivotNativeWindow
import Mathlib.Tactic

/-! The edited state determines the guards, old links and all unchanged rows needed for publication. These facts are consequences of the physical call. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

structure Snapshot (D : Physical.Directory) (h : Storage) (s : Memory) (dir l r : ℕ)
    (A B : List Cell) (I : Inputs) (d : Bool) (p : Point) (L left right : List Point)
    (loc : Point → ℕ) : Prop where
  staged : Staged s (I.replace d p L) dir l r A B loc I.visible
  bases : BasesFrom D A B
  old : I.visible=left++p::right
  now : (I.replace d p L).visible=left++I.report (I.replace d p L)++right
  guards : Doubly h (left.map loc++[loc p]++right.map loc)
  incoming : Incoming h I loc
  nil_ : s.regs 0=.nil
  lo : s.regs 4=Publish.encode loc left.getLast?
  hi : s.regs 5=Publish.encode loc right.head?
  keep : ∀q∈I.visible,q∈(I.replace d p L).visible → ∀f : Fin 9,f=1 ∨ f=5 ∨ f=6 →
    FingerTree.Code.read s.heap (loc q) f=FingerTree.Code.read h (loc q) f
  blank : ∀q∈(I.replace d p L).points,q∉I.visible → FingerTree.Code.read s.heap (loc q) 5=some .nil

theorem snapshot (ready : Ready a I dir l r A B es)
    (align_ : ∀p∈(A++B).map Cell.point,locate es p=start p)
    (house : Resident D dir l r A B I start a.heap) (clean : Clean a.heap I start)
    (legal : LegalReplace I d p L) (gone : p∉L) (away : p∉I.side (!d))
    (call : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (cut : I.visible=left++p::right) :
    Snapshot D a.heap w dir l r first_ second_ I d p L left right loc ∧
    ∀q∈I.points,loc q=start q := by
  have diff := absent ready legal gone away
  have stable (q : Point) (hq : q∈I.points) : loc q=start q := by
    have mem := points_of_ready ready hq
    exact (call.stable q mem).trans (align_ _ mem)
  have visible (q : Point) (hq : q∈I.visible) : loc q=start q :=
    stable _ (upperVertices_subset _ (mem_upperChain.mp hq))
  have prior : Doubly a.heap (left.map loc++loc p::right.map loc) := by
    have list_ := house.neighbors
    rw [←List.map_eq_map_iff.mpr visible,cut,List.map_append,List.map_cons] at list_
    exact list_
  have id : locate es p=loc p := (call.stable _ (points_of_ready ready
    (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))).symm
  obtain ⟨before,after⟩ := prior.guards
  rw [List.getLast?_map] at before
  rw [List.head?_map] at after
  have now : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice diff legal.union_shrinks
      (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) cut
  refine ⟨⟨call.historical,call.bases,cut,now,?_,align _ visible house.bridges,call.empty,
    ?_,?_,?_,?_⟩,stable⟩
  · simpa [List.append_assoc] using prior
  · have eq := (Option.some.inj (call.left.symm.trans (id ▸ before)))
    simpa [name,Publish.encode,Option.map_map,Function.comp_def] using eq
  · have eq := (Option.some.inj (call.right.symm.trans (id ▸ after)))
    simpa [name,Publish.encode,Option.map_map,Function.comp_def] using eq
  · intro q hq current f hf
    have ne : q≠p := by rintro rfl; exact diff (upperVertices_subset _ (mem_upperChain.mp current))
    have field := call.saved _ current ne f (by rcases hf with rfl|rfl|rfl <;> decide)
    rw [field,ite_eq_right (no_prior ready.legal legal gone hq)]
    rw [←call.stable _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp hq)))]
  · intro q hq hidden
    have ne : q≠p := fun eq => diff (eq ▸ hq)
    rw [call.stored _ hq ne _ (by decide)]
    split
    · rfl
    · rename_i missing
      have prior_ := was hq missing
      rw [align_ _ (points_of_ready ready prior_)]
      exact clean _ prior_ hidden

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
