module

public import DCH.Hull.ChartSlotGroveDeferred
public import DCH.Hull.ChartSlotGrovePacket
import Mathlib.Tactic

/-! The exposed interval detects precisely when postponement must end. If no reported point is marked deleted, a single archived erasure leaves a clean, live root and returns the correct interval in order. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer Catalog
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j h : ℕ} {m k : Rows 6} {ids : List ℕ} {d : Table (epochHeight j)}
  {stack count : Word}

open Epoch.Group
open Lift (Visible erased_target target_member erased_live hidden_chain)
open Lift.Owner (chain)
variable {v : Tagged hs hp j} {db : Slot.Table (epochHeight j)} {p : Point}
  {dir : JoinDelete.Physical.Directory} {H : Rows 9}

variable {past : Archived rep j}
  {i : Route (epochHeight j)} {node : ℕ} {X : List Merger.Physical.Cell}

open JoinDelete (closure_eq_of_vertices_live)
open Lift.Owner (removedLines)
variable {big : 256≤j} {live : p∈v.data.live}

def CleanReport (v : Tagged hs hp j) (past : Archived rep j)
    (p : Point) (live : p∈v.data.live) :=
  ∀q∈packet (past (Slot.target v p live)).lines p,q∈v.data.live

theorem Postponed.packet_iff (ok : Postponed v past) :
    CleanReport v past p live ↔
      UpperChain ((past (Slot.target v p live)).lines.erase p)=
        UpperChain ((removedLines v p live).erase p) := by
  let u := Slot.target v p live
  let S := (past u).lines
  let T := removedLines v p live
  have eq : T=S ∩ v.data.live := ok.live _ (Slot.target_active v p live)
  have prior : UpperChain T=UpperChain S := ok.hull _ (Slot.target_active v p live)
  have sub : T.erase p⊆S.erase p := by
    rw [eq]; exact Finset.erase_subset_erase _ Finset.inter_subset_left
  change _ ↔ UpperChain (S.erase p)=UpperChain (T.erase p)
  constructor
  · intro clean
    have cl := closure_eq_of_vertices_live sub (by
      intro q hq
      have ht := mem_upperChain.mpr (mem_vertexFinset.mp hq)
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp (upperVertices_subset _ (mem_upperChain.mp ht))
      apply Finset.mem_erase.mpr
      refine ⟨ne,?_⟩
      by_cases top : q∈UpperChain S
      · rw [←prior] at top
        exact upperVertices_subset _ (mem_upperChain.mp top)
      rw [eq]
      exact Finset.mem_inter.mpr ⟨mem,clean _ (List.mem_filter.mpr ⟨ht,decide_eq_true top⟩)⟩)
    have vs : vertexFinset (S.erase p) = vertexFinset (T.erase p) := by
      ext q; simp only [mem_vertexFinset,upperVertices,cl]
    unfold UpperChain
    rw [vs]
  intro hh q hq
  have top : q∈UpperChain (S.erase p) := (List.mem_filter.mp hq).1
  rw [hh] at top
  have mem := Finset.mem_of_mem_erase (upperVertices_subset _ (mem_upperChain.mp top))
  rw [eq] at mem
  exact (Finset.mem_inter.mp mem).2

theorem Postponed.packet_eq (ok : Postponed v past) (clean : CleanReport v past p live) :
    packet (past (Slot.target v p live)).lines p=packet (removedLines v p live) p := by
  have same : UpperChain (removedLines v p live)=UpperChain (past (Slot.target v p live)).lines :=
    ok.hull _ (Slot.target_active v p live)
  unfold packet JoinDelete.ReplyPath.reply JoinDelete.newlyVisible
  rw [same,ok.packet_iff.mp clean]

def updatedArchive (v : Tagged hs hp j) (past : Archived rep j) (p : Point)
    (live : p∈v.data.live) : Archived rep j :=
  let r := Slot.target v p live
  Function.update past r ((BlockState.primary hs).erase (past r) p).ret

theorem Postponed.restore (ok : Postponed v past) (p : Point) (big live)
    (new_ : Block rep)
    (sub : new_.lines⊆(past (Slot.target v p live)).lines)
    (represented : new_.lines ∩ (v.data.live.erase p)=(removedLines v p live).erase p)
    (mass : new_.weight=(past (Slot.target v p live)).weight)
    (hull : UpperChain new_.lines=UpperChain ((removedLines v p live).erase p)) :
    Postponed (v.erase p big live).ret (Function.update past (Slot.target v p live) new_) := by
  let after_ := Function.update past (Slot.target v p live) new_
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  have inside (u) : (after_ u).lines⊆(past u).lines := by
    by_cases eq : u=Slot.target v p live
    · subst u;rw [show after_ _=new_ from Function.update_self ..];exact sub
    rw [show after_ u=past u from Function.update_of_ne eq ..]
  constructor
  · rw [ranks]
    exact fun i hi k hk ne => (ok.apart i hi k hk ne).mono (inside _) (inside _)
  · intro k hk
    rw [ranks] at hk
    rw [erased_live]
    by_cases eq : k=Slot.target v p live
    · subst k
      rw [erased_target,Function.update_self,represented]
      exact (BlockState.primary hs).erase_set _ _ (target_member v p live)
    rw [others _ eq,Function.update_of_ne eq,ok.live _ hk]
    have off : p∉(past k).lines := fun hp =>
      Finset.disjoint_left.mp (ok.apart k hk _ (Slot.target_active v p live) eq) hp (ok.current live)
    ext q
    simp only [Finset.mem_inter,Finset.mem_erase]
    grind
  · intro k hk
    rw [ranks] at hk
    by_cases eq : k=Slot.target v p live
    · subst k;rw [erased_target,Function.update_self,mass]
      exact (BlockState.eraseCall hs _ _).property.weight.trans (ok.mass _ hk)
    rw [others _ eq,Function.update_of_ne eq];exact ok.mass _ hk
  · intro k hk
    rw [ranks] at hk
    unfold chain
    by_cases eq : k=Slot.target v p live
    · subst k;rw [erased_target,Function.update_self,hull]
      exact congrArg UpperChain ((BlockState.primary hs).erase_set _ _ (target_member v p live))
    rw [others _ eq,Function.update_of_ne eq];exact ok.hull _ hk
  · rw [ranks]
    exact fun i hi _ h => ok.known _ hi _ (inside i h)

theorem Postponed.update (ok : Postponed v past) (big : 256≤j) (clean : CleanReport v past p live) :
    Postponed (v.erase p big live).ret (updatedArchive v past p live) := by
  let out := (BlockState.primary hs).erase (past (Slot.target v p live)) p
  have lines : out.ret.lines=(past (Slot.target v p live)).lines.erase p :=
    (BlockState.primary hs).erase_set _ _ (ok.current live)
  apply ok.restore p big live out.ret
  · rw [lines];exact Finset.erase_subset ..
  · rw [lines,removedLines,ok.live _ (Slot.target_active v p live)]
    ext q; simp only [Finset.mem_inter,Finset.mem_erase];tauto
  · exact (BlockState.eraseCall hs _ _).property.weight
  · rw [lines];exact ok.packet_iff.mp clean

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
