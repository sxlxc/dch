module

public import DCH.Merger.Machine.ScanPivotDynamicAttach
import Mathlib.Tactic

/-! Tie every splitter recursion to the actual RecordedEvents tree. A suspended cell retains its descriptor and both the address and test invariants. An inverted band has no splitter index. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

variable {U : Finset Point} {w : EdgeWindows S U}
  {events : List (PhaseEvent S T G)} {bands : List (StoredBand S T G)} {r : Descriptor} {before m : ℕ}
  {log : RecordedEvents w p q s events}

inductive Archive (heap : Storage) (loc : Point → ℕ) :
    List (StoredBand S T G) → List Descriptor → ℕ → Prop
  | nil : Archive heap loc [] [] 0
  | save {p q state xs rec_ fee bs rs k} (win : Window heap loc state.rows xs)
      (prepared : Ready heap xs state rec_ fee)
      (tail : Archive heap loc bs rs k) :
      Archive heap loc (.normal p q state::bs) (rec_::rs) (fee+k)
  | inverted {e g bs rs k} (tail : Archive heap loc bs rs k) :
      Archive heap loc (.inverted e g::bs) rs k

theorem Archive.append {l u : List (StoredBand S T G)} {a b : List Descriptor} {x y : ℕ}
    (head : Archive heap loc l a x) (tail : Archive heap loc u b y) :
    Archive heap loc (l++u) (a++b) (x+y) := by
  induction head with
  | nil => simpa using tail
  | save win held _ ih => rw [Nat.add_assoc];exact .save win held ih
  | inverted _ ih => exact .inverted ih

inductive Visit (heap : Storage) (loc : Point → ℕ) (w : EdgeWindows S U) :
    {p q : SiteEnd S T G} → {s : PayloadState S} → {events : List (PhaseEvent S T G)} →
      RecordedEvents w p q s events → List ℕ → Descriptor → ℕ → List Descriptor → ℕ → ℕ → Prop
  | collapsed {p q : SiteEnd S T G} {s : PayloadState S} {xs : List ℕ} {r : Descriptor} {m : ℕ} (same : p.point.1=q.point.1) :
      Visit heap loc w (.stop p q s) xs r m [] 0 0
  | paused {p q : SiteEnd S T G} {s : PayloadState S} {xs : List ℕ} {r : Descriptor} {m : ℕ} { next k u} {f : PayloadQuery s p q} (v : PayloadPause f)
      (call : Stop (loc:=loc) heap xs v r next m k u) :
      Visit heap loc w (.stop p q s) xs r m [next] k u
  | selected {p q : SiteEnd S T G} {s : PayloadState S} {xs : List ℕ} {r : Descriptor} {m : ℕ} { out k extra_ extra' F H A B i j}
      {f : PayloadQuery s p q} {v : PayloadPivot f} {c : PointCertificate S T G} {same l t}
      {first : RecordedEvents w p (.selected c) (.fresh v.left) F}
      {last : RecordedEvents w (.selected c) q (.fresh v.right) H}
      (call : Divide heap loc xs v r m out k)
      (front : Visit heap loc w first (xs.take (v.rank+1)) (vacant out.left)
        (Dynamic.bank out.left) A i extra_)
      (back : Visit heap loc w last (xs.drop v.rank) (vacant out.right)
        (Dynamic.bank out.right) B j extra') :
      Visit heap loc w (.selected v c same l t first last) xs r m (A++B) (k+i+j) (extra_+extra')
  | inverted {p q : SiteEnd S T G} {s : PayloadState S} {xs : List ℕ} {r : Descriptor} {m : ℕ} { out k extra_ extra' F H A B i j left right a b ys us}
      {f : PayloadQuery s p q} {v : PayloadPivot f} {e g : EdgeEquality S T G} {hit}
      {first : RecordedEvents w p (.equality e) (.fresh (trimSlice .high e.point.1 v.left).1) F}
      {last : RecordedEvents w (.equality g) q (.fresh (trimSlice .low g.point.1 v.right).1) H}
      (call : Divide heap loc xs v r m out k)
      (high : Trim heap .high e.point.1 out.left left a)
      (low : Trim heap .low g.point.1 out.right right b)
      (front : Visit heap loc w first ys (vacant left) (Dynamic.bank left) A i extra_)
      (back : Visit heap loc w last us (vacant right) (Dynamic.bank right) B j extra') :
      Visit heap loc w (.inverted v e g hit first last) xs r m (A++B) (k+a+b+i+j) (extra_+extra')

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
