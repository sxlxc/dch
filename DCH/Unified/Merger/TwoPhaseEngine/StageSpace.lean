module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name volume)
open ColumnRay
open SplitterFast (fastSplitter)
open scoped Classical

/-- A singleton scan can duplicate one pivot per probe. The opening
contains at most 24 sites, so their peak allowances can be summed. -/
def itemRate := (6 + fastSplitter.C) * 1280 + fastSplitter.C * 1280 + 4623

def stageAllowance (c t k price : ℕ) := c + 4 + 3*t + 6 + k*256 + 24*price

def C_tp_space := stageAllowance SpineCore.C_spine C_col_space fastSplitter.C itemRate

def stageCap (I : Inputs) (xs : List Point) (f : Heap) :=
  C_tp_space * (volume I + 1 + xs.length) + f.keys.card

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

private theorem room (s c t k n m f : ℕ) (size : s ≤ c*n + 4*m + f) :
    s + t*(3+m) + 6 + k*(1+256*n) ≤ (c + 4 + 3*t + 6 + k*256)*(n+1+m) + f := by
  nlinarith

include post
theorem front_size : t.size ≤ SpineCore.C_spine * volume I + 4*xs.length + f.keys.card := by
  obtain ⟨_,_,slab⟩ := post.slab
  obtain ⟨_,_,_,before,fresh,live,ov,keys,_,count,_,domain⟩ := post.footprint.exact
  have old : h.keys.card ≤ SpineCore.C_spine * volume I := by
    rw [ov.keys,live.placed.size]
    have := live.graph.incident_space slab.logical
    have := List.toFinset_card_le (l:=x.all)
    have := slab.logical.size
    have := Nat.mul_le_mul_right (volume I) SpineCore.core_le
    rw [Nat.add_mul] at this
    omega
  have sub : t.heap.keys ⊆ h.keys ∪ fresh ∪ f.keys := by
    rw [post.split.eq,←keys]
    simp only [Finmap.keys_union]
    intro i m
    rcases Finset.mem_union.mp m with a|a
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ a))
    rcases Finset.mem_union.mp a with a|a
    · rcases (domain i).mp (Finmap.mem_keys.mp a) with hit|⟨hit,_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hit)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finmap.mem_keys.mpr hit)))
    exact Finset.mem_union_right _ a
  have le : fresh.card ≤ 4*xs.length := by rw [count];split <;> omega
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right ((Finset.card_union_le ..).trans (Nat.add_le_add old le)) _))

theorem front_inner {z : SiteData} (m : z ∈ rows.map Prod.snd) :
    z.inner.length ≤ 256*volume I := by
  obtain ⟨_,_,slab⟩ := post.slab
  have mem := (slab.plain _ m).1
  obtain ⟨as,bs,eq⟩ := List.append_of_mem mem
  have bound := slab.logical.capacity
  simp only [slots,eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at bound
  omega

omit post in
private theorem reserve_room (s c t k n m f price : ℕ) (size : s ≤ c*n + 4*m + f) :
    s + t*(3+m) + 6 + k*(1+256*n) + 24*price*(n+1+m) ≤
      stageAllowance c t k price*(n+1+m) + f := by
  unfold stageAllowance
  rw [Nat.add_mul (_ + k*256)]
  have := room _ _ t k _ _ _ size
  omega

theorem stage_scan_space :
    t.size + C_col_space*(3+xs.length) + 6 + fastSplitter.C*(1+256*volume I) +
      24*itemRate*(volume I+1+xs.length) ≤ stageCap I xs f := by
  exact reserve_room t.size SpineCore.C_spine C_col_space fastSplitter.C (volume I) xs.length f.keys.card itemRate (front_size post)

theorem stage_space :
    t.size + C_col_space*(3+xs.length) + 6 + fastSplitter.C*(1+256*volume I) ≤
      stageCap I xs f := (Nat.le_add_right ..).trans (stage_scan_space post)

theorem stage_patch_space : t.size + C_col_space*(3+xs.length) ≤ stageCap I xs f :=
  (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (stage_space post))

end DCH.Unified.Merger.TwoPhaseEngine
