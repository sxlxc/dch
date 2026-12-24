module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WalkTarget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Walk
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open FingerTree24SplitJoin (Rep)
open SplitterFast (fastSplitter)
open GuardWindowBridge Schedule Crossing
open scoped Classical

variable {s : State} {f phy : Heap} {z : SiteData} {b : Bool} {c : Crossing.Contact} {v : Loc}
    {pool : Finset Point} {es : Entries} {events : List Event} {p q l r w : Word}

theorem emit_runs {n : ℕ} {pre xs : SplitterIO.Entries} {x : ℝ × Word}
    {vs : List Loc} {ks : List ℝ}
    (a : Discovery (aimed s z b) f z b c v)
    (issueData : NewIssue (aimed s z b) f z b c v phy pool es events)
    (pos : (low s).reg 0 = .ptr z.addr) (head : f.lookup z.addr = some (siteRow z p q l r))
    (cursor : saved s anchor = .ptr z.addr) (key : target s z b = x.2)
    (tail : saved s (arg 8) = w) (live : x.2 ≠ .nil) (first : ∀ y ∈ pre, y.2 ≠ x.2)
    (rep : Rep z.handle p q z.entries n z.storage) (part : Split s.heap z.storage f)
    (phi : z.splitterPhi = fastSplitter.openPhi z.entries n)
    (cut : z.entries = traversal b (pre ++ x::xs)) (len : z.keys.length = z.inner.length)
    (rest : ks.zip (vs.map fun v => Word.ptr v.cache) = traversal b xs)
    (size : ks.length = vs.length) :
    ∃ t k y, (dispatch b).Runs s t (k+5) (s.size+2) ∧ Result t z y b c l r w ∧
      Emitted t c b v phy pool es events ∧ y.inner.length < z.inner.length ∧
      (∀ i, i ≠ Emit.source 3 → i ≠ arg 7 → saved t i = saved s i) ∧
      k + siteReserve y ≤ siteReserve z := by
  obtain ⟨t,k,y,run,res,out,short,keep,pay,_⟩ := Crossing.emit_runs a issueData (aimed_pos pos b) head
    ((aimed_keep _ _ _ _ (by decide)).trans cursor) ((aimed_target ..).trans key)
    ((aimed_keep _ _ _ _ (by decide)).trans tail) live first rep part phi cut len rest size
  obtain ⟨d,lk⟩ := a.bound
  rw [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1] at lk
  have zero : saved (aimed s z b) (arg 9) = .nil := by
    have h := issueData.zero
    cases b <;> simpa +decide [staged,saved,Store.extra,Store.put,slot] using h
  rw [aimed_keep _ _ _ _ (by decide)] at zero
  exact ⟨t,k,y,hit_runs pos ((swapSplit part).read head) ⟨d,(swapSplit part).read lk⟩ zero
    (by rw [key];exact live) run,res,out,short,
    fun i e diff => (keep i e).trans (aimed_keep _ _ _ _ diff),pay⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Walk
