module

public import DCH.Merger.Machine.ScanPivotDynamicRebase
public import DCH.Splitter.ProbeDynamicJoin
import Mathlib.Tactic

/-! Joined search activation retains both wing layouts until success. The control invariant for the deterministic hit rank survives each pause and each transport of the numeric slot. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Joined Ptr} {a b : ℕ} {start : Bool}

theorem unique (win : Window heap loc s.rows xs) : Dynamic.Unique (row xs) s.rows.size := by
  rw [←win.length]
  intro i j hi hj eq
  have ne (k : ℕ) : row xs (k+1)≠.start := by
    simp only [row,pointer]
    cases xs[k]? <;> simp
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (ne j eq.symm).elim
  | succ i =>
    cases j with
    | zero => exact (ne i eq).elim
    | succ j =>
      rcases lt_or_ge i xs.length with lt|ge
      · rw [row_real lt] at eq
        rcases lt_or_ge j xs.length with lt'|ge'
        · rw [row_real lt'] at eq
          exact congrArg Nat.succ ((List.Nodup.getElem_inj_iff win.segment.unique).mp (Ptr.cell.inj eq))
        · rw [show j=xs.length by omega,row_final] at eq
          contradiction
      · rcases lt_or_ge j xs.length with lt'|ge'
        · rw [show i=xs.length by omega,row_final,row_real lt'] at eq
          contradiction
        · omega

def Localized (a b : ℕ) : SearchToken → Prop
  | .numeric n _ st => Local n a b (atPos st)
  | .gap .. => False

structure Mounted (xs : List ℕ) (s : PayloadState S) (a b : ℕ) (start : Bool)
    (z : Joined Ptr) : Prop where
  rows : z.rows=xs.map Ptr.cell
  left : z.start=a
  right : z.stop=b
  live : Prepared s a b start
  localized : Localized a b (numericToken s)

theorem mount_join (seq : z.rows=xs.map Ptr.cell) (l : z.start=a) (r : z.stop=b)
    (init : Deferred s a b) : Mounted xs s a b true z := by
  refine ⟨seq,l,r,init,?_⟩
  obtain ⟨guard,eq⟩ := init
  change Local s.rows.size a b (atPos s.state)
  rw [eq]
  exact begun guard

theorem Mounted.carry {V : Finset Point} {next : PayloadState V}
    (initial : Mounted xs s a b start z) (eq : numericToken s=numericToken next) :
    Mounted xs next a b start z :=
  ⟨initial.rows,initial.left,initial.right,(transported eq initial.live xs).1,eq ▸ initial.localized⟩

theorem Mounted.progress (loaded : Mounted xs s a b start z) (f : PayloadQuery s p q) :
    match ((s.state.shrink f.change).query (s.rows.oracle _ f.colors f.bits)).reply with
    | .split i _ => Reach s.rows.size a b i
    | .pause next _ => Local s.rows.size a b (atPos next) ∧ valid s.rows.size a b (atPos next) := by
  have h := loaded.live.carried
  have out := actual (h.1.shrinks f.change) (s.state.shrink f.change)
    (by rw [ProbeTree.Replay.shrink];exact loaded.localized) (by rw [ProbeTree.Replay.shrink];exact h.2)
    (s.rows.oracle _ f.colors f.bits)
  cases eq : ((s.state.shrink f.change).query (s.rows.oracle _ f.colors f.bits)).reply <;>
    rw [eq] at out <;> exact out

theorem suspend (win : Window heap loc s.rows xs) (ready : Mounted xs s a b start z)
    (v : PayloadPause f) :
    ∃k,Suspended heap loc xs (mount xs a b start (numericToken s)) a b v k ∧
      Mounted xs v.saved a b false z ∧
      k+opening v.saved a b false+z.saved≤opening s a b start+z.saved+44*f.answer.2+4 := by
  have later := ready.progress f
  rw [reply_pause (sl:=s.rows) v.observed] at later
  obtain ⟨k,run,cost⟩ := Junction.suspend win ready.live v
  refine ⟨k,run,⟨ready.rows,ready.left,ready.right,?_,later.1⟩,by omega⟩
  obtain ⟨_,_,_,_,_,_,prepared,_⟩ := run
  exact prepared

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
