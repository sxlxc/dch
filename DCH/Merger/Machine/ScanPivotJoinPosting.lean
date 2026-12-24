module

public import DCH.Merger.Machine.ScanPivotJoinResult
import Mathlib.Tactic

/-! A root swap does not enumerate its records. This inductive invariant relates the two virtual lists in order and distributes the one-time funds for lazy initialization to the exact newly activated slots. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open Exchange TreeSplitter
variable {S T : Finset Point} {K G : Finset Shortcut}
  {heap : Storage} {loc : Point → ℕ} {xs : List ℕ}
  {tab : CandidateTable S} {table : CandidateTable T} {a b : SiteEnd S T K}

inductive Attached (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) :
    {a b : SiteEnd S T K} → HeldCell tab a b → ℕ → Prop
  | payload {a b : SiteEnd S T K} (arc : Archived tab a b) : Attached heap loc xs (.payload arc) 0
  | fresh {p q : PointCertificate S T K} {read : ℝ → SiteInput S} {s : GapState read p q} {sep full rows frame keys}
      (ordinary : pending s.splitter=0) (other : ∀j,s.splitter≠.joined j) :
      Attached heap loc xs (.joined p q read s sep full rows frame keys) 0
  | gap {p q : PointCertificate S T K} {read : ℝ → SiteInput S} {s : GapState read p q} {sep full rows frame keys}
      (j : SplitterJoin.Closed s.keys) (eq : s.splitter=.joined j)
      (live : Window heap loc full (segmentOf xs full))
      (held : Deferred (s.activate (tab:=tab) sep full rows frame keys).saved j.blocks.left.size j.stop) :
      Attached heap loc xs (.joined p q read s sep full rows frame keys)
        (64*(j.stop-j.blocks.left.size))

theorem attach (data_ : Memory heap loc tab xs) (c : HeldCell tab a b) :
    Attached heap loc xs c (64*bill c) := by
  cases c with
  | payload arc => exact .payload arc
  | joined p q read s sep full rows frame keys =>
    rw [bill]
    cases mode : s.splitter with
    | empty => exact .fresh (by rw [mode];rfl) (fun j => by rw [mode];intro bad;cases bad)
    | tree => exact .fresh (by rw [mode];rfl) (fun j => by rw [mode];intro bad;cases bad)
    | joined j =>
      rw [show pending (.joined j)=j.stop-j.blocks.left.size by
        change j.blocks.fresh.length=_
        rw [j.stop_ok];omega]
      exact .gap j mode (data_.slice frame.backing) (gap s sep rows frame keys j mode).1

inductive Posting (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (tab : CandidateTable S) :
    List (Exchange.Record tab T K) → List (Exchange.Record tab T K) → ℕ → Prop
  | nil : Posting heap loc xs tab [] [] 0
  | cons {r : Exchange.Record tab T K} {rs qs t k}
      (case_ : Attached heap loc xs r.handle k) (tail : Posting heap loc xs tab rs qs t) :
      Posting heap loc xs tab (r::rs) (r.active::qs) (k+t)

theorem post (data_ : Memory heap loc tab xs) (rs : List (Exchange.Record tab T K)) :
    Posting heap loc xs tab rs (rs.map Record.active) (64*due rs) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rw [show due (r::rs)=bill r.handle+due rs by rfl,Nat.mul_add]
    exact .cons (attach data_ r.handle) ih

theorem exchanged {u v : SiteEnd T S G} {s : Sites table u v}
    {r : Opposite (K:=K) tab s.bands}
    {p : Sites tab a b} {q : Opposite (K:=G) table p.bands}
    (same : Swapped s r p q) (data_ : Memory heap loc tab xs) :
    Posting heap loc xs tab (outside r) (inside p) (64*due (outside r)) ∧
    outside q=inside s := by
  rw [same.forward,same.reverse]
  exact ⟨post data_ _,rfl⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
