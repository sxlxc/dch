module
public import DCH.Unified.Merger.DisjointCoreWindow.JoinPacket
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

variable {s t : ArchivePath.State} {z : SiteData} {h f : Heap}
  {vs : List Loc} {r : ℝ} {p q w : Word}

def combined (a b : SiteData) (vs : List Loc) (r : ℝ) (root : Word) (p : ℕ) (g : Heap) :
    SiteData :=
  { a with
    hi := b.hi, inner := a.inner ++ vs ++ b.inner,
    keys := a.keys ++ vs.map (key r) ++ b.keys, handle := root, storage := g,
    splitterPhi := p, closed := true, owner := none, leftUsed := false, rightUsed := false }

theorem combined_entries (a b : SiteData) (vs : List Loc) (r : ℝ) (root : Word) (p : ℕ) (g : Heap)
    (len : a.keys.length = a.inner.length) :
    (combined a b vs r root p g).entries = a.entries ++ vs.map (entry r) ++ b.entries := by
  simp only [SiteData.entries,combined,List.map_append]
  rw [List.zip_append (by simp [len]),List.zip_append (by simp [len]),entries]

theorem join_payment {a b : SiteData} {vs : List Loc} {r : ℝ} {root : Word} {p w : ℕ} {g : Heap}
    (fee : w+p ≤ a.splitterPhi + b.splitterPhi + (fastSplitter.C+78)*(1+vs.length)) :
    w + siteReserve (combined a b vs r root p g) ≤ siteReserve a + siteReserve b +
      (treeRate+rate_sp*78)*(1+vs.length) := by
  have scaled := Nat.mul_le_mul_left rate_sp fee
  have work : w ≤ rate_sp*w := by simpa using Nat.mul_le_mul_right w rate_sp_pos
  have reserve := Nat.mul_le_mul_right (1+vs.length) treeRate_le
  rw [Nat.mul_add,Nat.mul_add rate_sp,Nat.mul_add rate_sp,← Nat.mul_assoc,
    Nat.mul_add rate_sp fastSplitter.C,Nat.add_mul] at scaled
  rw [Nat.add_mul,Nat.add_mul] at reserve
  simp only [siteReserve,combined,List.length_append,Nat.mul_add I_walk]
  rw [Nat.add_mul treeRate]
  rw [Nat.mul_add I_walk,Nat.mul_one] at reserve
  omega

/-- Consume both physical open trees and the locator packet. Only the joined
closed splitter and the original external frame remain on the heap. -/
theorem joinSites_runs {a b : SiteData} {m n : ℕ}
    (path : Path s.heap (s.reg 1) (s.reg 0) vs) (rad : s.reg 2 = .scalar r)
    (left : Rep (s.reg 37) (s.reg 38) (s.reg 39) a.entries m a.storage)
    (right : Rep (s.reg 40) (s.reg 41) (s.reg 42) b.entries n b.storage)
    (la : a.keys.length = a.inner.length) (lb : b.keys.length = b.inner.length)
    (pa : a.splitterPhi = fastSplitter.openPhi a.entries m)
    (pb : b.splitterPhi = fastSplitter.openPhi b.entries n)
    (part : Split s.heap (a.storage ∪ b.storage) f) (dis : a.storage.Disjoint b.storage)
    (ord : ((a.entries ++ vs.map (entry r) ++ b.entries).map Prod.fst).Pairwise (· < ·)) :
    ∃ t g p work, joinMiddle.Runs s t work (max (s.size+vs.length)
        (f.keys.card + fastSplitter.C*(1+a.inner.length+vs.length+b.inner.length))) ∧
      let z := combined a b vs r (t.reg 0) p g
      Split t.heap z.storage f ∧ (∃ color, fastSplitter.closed z.handle z.entries color
        z.splitterPhi z.storage) ∧ z.keys.length = z.inner.length ∧
      work + siteReserve z ≤ siteReserve a + siteReserve b + (treeRate+rate_sp*78)*(1+vs.length) := by
  obtain ⟨t,g,p,w,go,sp,tree,fee⟩ := joinMiddle_runs path rad left right part dis ord
  have len (z : SiteData) (h : z.keys.length = z.inner.length) : z.entries.length = z.inner.length :=
    by simp [SiteData.entries,h]
  rw [len a la,len b lb] at go
  rw [← pa,← pb] at fee
  refine ⟨t,g,p,w,go,sp,?_,by simp [combined,la,lb],join_payment fee⟩
  rw [combined_entries a b vs r _ p g la]
  exact ⟨_,tree⟩

end PacketSite

end DCH.Unified.Merger.DisjointCoreWindow
