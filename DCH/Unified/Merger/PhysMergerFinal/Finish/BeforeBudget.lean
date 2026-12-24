module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeWire
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSuffix
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Before
open SpineCore.Init

def space (A : ℕ) := Finish.space A + 1536
def time (A B : ℕ) := Finish.time A B + (weight + 115)

theorem peak {A n : ℕ} {side flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point}
    {xs : List Point} {root : ℕ} {x : Data} {h : Heap} {w : SpineBack.Window} {u : Name}
    (edit : PerturbedEdit I K side p xs J G flip)
    (initial : Fuse.Ready J G u root x h)
    (seg : spine x = w.sites.full) :
    Finish.space A * (volume I + xs.length) + n + 6*w.sites.mid.length ≤
      space A * (volume I + xs.length) + n := by
  have small (vs : List Point) : (DCH.Merger.splice p xs vs).length ≤ vs.length + xs.length := by
    induction vs with
    | nil => simp [DCH.Merger.splice]
    | cons v vs ih =>
      by_cases h : v = p
      · simp [DCH.Merger.splice,h]; omega
      simp [DCH.Merger.splice,h]; omega
  have bound : volume J ≤ volume I + xs.length := by
    rw [←(ordinaryEdit edit).2]
    cases side <;> simp only [volume,Inputs.replace,Inputs.write,Inputs.side,Bool.false_eq_true,
      ite_true,ite_false] <;> have l := small I.left <;> have r := small I.right <;> omega
  obtain ⟨base,outer,tab,live,ov⟩ := initial.graph
  have nd : ((spine x).map SiteData.addr).Nodup := SpineBack.unique live
  have sub := nd.length_le_of_subset (List.map_subset SiteData.addr (Extract.in_archive ov))
  rw [List.length_map,List.length_map,seg,Slice.full,List.length_append,List.length_append] at sub
  have cap := initial.logic.capacity
  unfold DisjointCore.slots at cap
  rw [space,Nat.add_mul]
  omega

theorem pay {i j n k a b e e₀ e₁ m t v c A B u : ℕ}
    (size : 1 + v ≤ u)
    (bill : i + j + (a + price*m + c) ≤ k + Finish.time A B * u)
    (more : n ≤ c + 2*Selective.speed*t)
    (scan : t+e₁ ≤ e + 8*m) (loc : e ≤ e₀ + v) (eq : b = a) :
    i + (j+n+4+26*v+Fuse.Machine.rate*t+47*m+85) + (b + weight*e₁) ≤
      k + weight*e₀ + time A B * u := by
  have loss := Nat.mul_le_mul_left weight (scan.trans (Nat.add_le_add_right loc _))
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm weight 8] at loss
  have add := Nat.mul_le_mul_left weight (show v ≤ u by omega)
  have combined : weight*t = 2*Selective.speed*t + Fuse.Machine.rate*t := Nat.add_mul ..
  rw [time,Nat.add_mul,Nat.add_mul weight]
  rw [price,Nat.add_mul,Nat.mul_assoc 8] at bill
  omega

end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
