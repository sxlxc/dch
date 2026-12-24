module
public import DCH.Unified.Merger.DisjointCoreWindow.InsertPacket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

open SplitterFast (K_step)
variable {s : ArchivePath.State} {z : SiteData} {a h f : Heap} {vs : List Loc} {right : Bool}

def extended (z : SiteData) (side right : Bool) (vs : List Loc) (root : Word) (n : ℕ)
    (a : Heap) :=
  opened z side (attach right vs z.inner) (attach right (vs.map fun v => v.point.pt.1) z.keys)
    root n a

theorem extended_entries (len : z.keys.length = z.inner.length) (side right : Bool)
    (vs : List Loc) (root : Word) (n : ℕ) (a : Heap) :
    (extended z side right vs root n a).entries = attach right (vs.map rawEntry) z.entries := by
  have zip : (vs.map fun v => v.point.pt.1).zip (vs.map fun v => Word.ptr v.cache) =
      vs.map rawEntry := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [rawEntry] at ih ⊢;exact ih
  cases right
  · change ((_ ++ z.keys).zip ((vs ++ z.inner).map _)) = _ ++ _
    rw [List.map_append,List.zip_append (by simp),zip];rfl
  change ((z.keys ++ _).zip ((z.inner ++ vs).map _)) = _ ++ _
  rw [List.map_append,List.zip_append (by simp [len]),zip];rfl

theorem packet_credit {work n m : ℕ} {root : Word} {side : Bool}
    (len : z.keys.length = z.inner.length)
    (fee : work + fastSplitter.openPhi (attach right (vs.map rawEntry) z.entries) n ≤
      z.splitterPhi + K_step*m + (fastSplitter.C+8)*vs.length + 1) :
    (29 + 1 + (work+1+33)) + siteReserve (extended z side right vs root n a) ≤
      siteReserve z + C_win_res*(1+vs.length) + rate_sp*(K_step*m) := by
  have scaled := Nat.mul_le_mul_left rate_sp fee
  have paid : work ≤ rate_sp*work := by simpa using Nat.mul_le_mul_right work rate_sp_pos
  have budget := Nat.mul_le_mul_right vs.length treeRate_le
  have unit := treeRate_le
  have pos := rate_sp_pos
  have length : (extended z side right vs root n a).inner.length = z.inner.length + vs.length := by
    cases right <;> simp [extended,opened,attach,Nat.add_comm]
  have phi : (extended z side right vs root n a).splitterPhi =
      fastSplitter.openPhi (attach right (vs.map rawEntry) z.entries) n :=
    congrArg (fun es => fastSplitter.openPhi es n) (extended_entries len side right vs root n a)
  rw [siteReserve,siteReserve,phi,length,C_win_res]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add rate_sp z.splitterPhi,
    ← Nat.mul_assoc rate_sp (fastSplitter.C+8),Nat.mul_add rate_sp fastSplitter.C,
    Nat.add_mul _ _ vs.length,Nat.mul_one] at scaled
  rw [Nat.add_mul,Nat.add_mul] at budget
  rw [Nat.mul_add I_walk,Nat.mul_add _ 1,Nat.mul_one,Nat.add_mul treeRate]
  simp only [Nat.mul_comm rate_sp 8,Nat.mul_comm rate_sp 78,Nat.mul_assoc 8,
    Nat.mul_assoc 78] at scaled ⊢
  omega

end PacketSite
end DCH.Unified.Merger.DisjointCoreWindow
