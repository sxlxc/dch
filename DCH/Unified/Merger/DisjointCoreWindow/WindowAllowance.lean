module
public import DCH.Unified.Merger.DisjointCoreWindow.SideLists
public import DCH.Unified.Merger.DisjointCoreWindow.DirectPacket
public import DCH.Unified.Merger.DisjointCoreWindow.ExtendSite
public import DCH.Unified.Merger.DisjointCoreWindow.JoinCredit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath

open PacketSite SideQueue
open DisjointCoreCreate.Payload (key)



def C_win_res : ℕ := treeRate + rate_sp * 78

theorem build_rate : treeRate + 112 ≤ C_win_res := by
  have : 1 + coreOracleCost ≤ rate_sp := oracle_rate
  have := oracle_room
  unfold C_win_res
  omega

/-- The charge counts one unit for each build or join in addition to the
packet length. A single extension uses one unit. -/
inductive PacketPayment : List SiteData → List SiteData → ℕ → ℕ → Prop
  | unchanged (zs : List SiteData) : PacketPayment zs zs 0 0
  | build (a : SiteData) (side : Bool) (vs : List Loc) (r : ℝ) (root : Word) (n work : ℕ) (g : Heap)
      (paid : work + siteReserve (opened a side vs (vs.map (key r)) root n g) ≤
        (treeRate+78)*(1+vs.length)+34) :
      PacketPayment [a] [opened a side vs (vs.map (key r)) root n g] (1+vs.length) work
  | extend (a b : SiteData) (work : ℕ)
      (paid : work + siteReserve b ≤ siteReserve a + treeRate + 34) :
      PacketPayment [a] [b] 1 work
  | join (a b : SiteData) (vs : List Loc) (r : ℝ) (root : Word) (n work : ℕ) (g : Heap)
      (paid : work + siteReserve (combined a b vs r root n g) ≤
        siteReserve a + siteReserve b + (treeRate+rate_sp*78)*(1+vs.length)) :
      PacketPayment [a,b] [combined a b vs r root n g] (1+vs.length) work
  | perm {zs ys as bs n work} (before : zs.Perm as) (after : ys.Perm bs)
      (pay : PacketPayment as bs n work) : PacketPayment zs ys n work
  | append {as bs cs ds n m w f} (left : PacketPayment as bs n w)
      (right : PacketPayment cs ds m f) : PacketPayment (as ++ cs) (bs ++ ds) (n+m) (w+f)
  | seq {as bs cs n m w f} (left : PacketPayment as bs n w) (right : PacketPayment bs cs m f) :
      PacketPayment as cs (n+m) (w+f)

variable {x : Data} {exL exR zs ys us : List SiteData} {a b c : SiteData}
  {xs : List Point} {vs : List Loc} {n m work fee : ℕ} {r : ℝ} {root : Word} {g : Heap}

theorem PacketPayment.bound (pay : PacketPayment zs ys n work) :
    work + archiveReserve ys ≤ archiveReserve zs + C_win_res * n := by
  induction pay with
  | unchanged => simp
  | build a side vs r root n work g paid =>
    have rate := Nat.mul_le_mul_right (1+vs.length) build_rate
    rw [Nat.add_mul] at paid rate
    simp only [archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  | extend a b w paid =>
    have := build_rate
    simp only [archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.mul_one]
    omega
  | join a b vs r root n w g paid =>
    simpa [archiveReserve,C_win_res] using paid
  | perm before after _ ih =>
    rw [archiveReserve,archiveReserve,(before.map siteReserve).sum_eq,(after.map siteReserve).sum_eq]
    exact ih
  | append _ _ l r =>
    rw [archive_append,archive_append,Nat.mul_add]
    omega
  | seq _ _ l r => rw [Nat.mul_add];omega

theorem PacketPayment.window (pay : PacketPayment zs ys n work) (units : n ≤ 1+xs.length)
    (reserve : archiveReserve exL + archiveReserve exR + archiveReserve zs = x.reserve) :
    work + archiveReserve exL + archiveReserve exR + archiveReserve (side ys false) +
      archiveReserve (side ys true) ≤ x.reserve + C_win_res * (1+xs.length) := by
  have := pay.bound
  have := Nat.mul_le_mul_left C_win_res units
  rw [Nat.add_assoc _ (archiveReserve (side ys false)),side_reserve]
  omega

theorem PacketSite.Built.payment {z : SiteData} {h f : Heap} {w : Word} {opposite : List Loc}
    {d : Bool} (post : Built g z h f w vs opposite r d work) :
    ∃ y : SiteData, y.polarity = d ∧ y.inner = vs ∧ y.closed = false ∧
      PacketPayment [z] [y] (1+vs.length) work ∧
      ∃ l u n, FingerTree24SplitJoin.Rep y.handle l u y.entries n y.storage := by
  obtain ⟨root,n,storage,_,l,u,_,_,_,_,tree,_,_,_,_,_,_,_,paid⟩ := post.result
  exact ⟨opened z d vs (vs.map (key r)) root n storage,rfl,rfl,rfl,
    .build z d vs r root n work storage paid,l,u,n,tree⟩

end DCH.Unified.Merger.DisjointCoreWindow
