module

public import DCH.Hull.ChartSlotGroveBalanceJournal
import Mathlib.Tactic

/-! Bound a published chain by the weight of the largest rank reached, including a promotion still in flight. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Balance
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}



variable {k n b rank : ℕ} {bs : List (List (Block rep))}

theorem below_rank {i : ℕ} (large : 1<b) (limit : b^i<b^(k+1)) : b^i≤b^k := by
  have le : i≤k := by
    by_contra! gt
    exact Nat.not_le.mpr limit (Nat.pow_le_pow_right (by omega) gt)
  exact Nat.pow_le_pow_right (by omega) le

theorem Levelled.power (ready : Levelled BlockState.Store.weight b n bs)
    (start : ∃i,n=b^i) (mem : out∈bs.flatten) : ∃i,out.weight=b^i := by
  induction bs generalizing n with
  | nil => simp at mem
  | cons q qs ih =>
    obtain ⟨same,_,tail⟩ := ready
    obtain ⟨i,rfl⟩ := start
    rcases List.mem_append.mp (show out∈q++qs.flatten from mem) with found|later
    · exact ⟨i,same _ found⟩
    exact ih tail ⟨i+1,(pow_succ' b i).symm⟩ later

theorem weight_width (v : Tagged hs hp j) (big : 256≤j) (p : Point) (live : p∈v.data.live)
    (few : v.data.count<degree j^(k+1)) :
    (v.data.frame.epoch.head.blocks.get (Slot.target v p live)).weight≤degree j^k := by
  let f := v.data.frame
  let r := Slot.target v p live
  let l := f.epoch.head.blocks.get r
  have mem : l∈(rankData f.epoch.head.blocks.get f.epoch.head.ranks).flatten := by
    rw [flatten_rank]
    exact List.mem_map_of_mem (Slot.target_active v p live)
  obtain ⟨i,power⟩ := (uniform v).power ⟨0,(pow_zero _).symm⟩ mem
  have size : l.weight≤v.data.count :=
    weight_le_history (BlockState.primary hs) f.epoch.shadow.layer f.epoch.valid.1 _ _
      f.epoch.valid.2.1 r
  have large : 1<degree j := Nat.lt_of_lt_of_le (show 1<2 by decide)
    (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1)
  exact power.le.trans (below_rank large (power.ge.trans_lt (size.trans_lt few)))

theorem width (v : Tagged hs hp j) (big : 256≤j) (p : Point) (live : p∈v.data.live)
    (few : v.data.count<degree j^(k+1)) :
    (v.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines.card≤degree j^k :=
  (BlockState.Store.fit _).trans (weight_width v big p live few)

theorem Levelled.journal (ready : Levelled BlockState.Store.weight b n bs)
    (large : 1<b) (start : ∃i,n=b^i) (same : seed.weight=n)
    (few : n+mass BlockState.Store.weight bs<b^(k+1)) :
    ∀e∈(Outer.journal hs b rank seed bs).steps,e.chain.length≤b^k := by
  induction bs generalizing n rank seed with
  | nil => simp [Outer.journal]
  | cons q qs ih =>
    obtain ⟨first,cap,tail⟩ := ready
    rw [Outer.journal]
    split
    · exact fun _ he => (List.not_mem_nil he).elim
    have len : q.length+1=b := by omega
    have weight : (q.map BlockState.Store.weight).sum=q.length*n :=
      equal_sum (P:=BlockState.primary hs) first
    have joined := group_mass (P:=BlockState.primary hs) (x:=seed) (b:=q) (g:=b) same len first
    have size : b*n+mass BlockState.Store.weight qs<b^(k+1) := by
      unfold mass at *
      rw [List.flatten_cons,List.map_append,List.sum_append,weight] at few
      rw [show b*n=q.length*n+n from len ▸ Nat.succ_mul q.length n]
      omega
    obtain ⟨i,rfl⟩ := start
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · apply (chain_fit _).trans
      apply joined.le.trans
      rw [←pow_succ']
      refine below_rank large ?_
      rw [pow_succ']
      exact (Nat.le_add_right _ _).trans_lt size
    exact ih (rank:=rank+1) tail ⟨i+1,(pow_succ' b i).symm⟩ joined size _ mem

theorem birth_width (v : Tagged hs hp j) (p : Point) (big room fresh)
    (few : v.data.count+1<degree j^(k+1)) :
    ∀e∈(v.data.frame.add p big room fresh).data.primary.births,e.chain.length≤degree j^k := by
  obtain ⟨r,chosen,_⟩ := Slot.tagged_choice v p big room fresh
  rw [chosen.births,(readJournal_ok hs _ _ _ _ _).2.2.1]
  have large : 1<degree j := Nat.lt_of_lt_of_le (show 1<2 by decide)
    (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1)
  refine (uniform v).journal large ⟨0,(pow_zero _).symm⟩ ((BlockState.primary hs).leaf_weight p) ?_
  have size : mass BlockState.Store.weight
      (rankData v.data.frame.epoch.head.blocks.get v.data.frame.epoch.head.ranks)=v.data.count :=
    v.data.frame.epoch.valid.2.1.2
  rw [size,Nat.add_comm]
  exact few

end Balance
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
