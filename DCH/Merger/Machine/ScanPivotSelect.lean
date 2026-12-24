module

public import DCH.Merger.Machine.ScanPivotPaired
import Mathlib.Tactic

/-! Either input can be edited first. A constant-time choice of roots exposes one of the two seeded descriptors. Use the corresponding locator read, replacement trace, report, and surviving fingers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))


open EqualityIndex.Pivot.Shared.Incremental


variable {e : Bool} {b : Builder I e} {z : Model I (!e) (I.side e).toFinset} {time f g : ℕ}

theorem PairBuild.select (created : PairBuild b z time f g) (d : Bool) :
    ∃X w ticks before,Select b.result.state d (X:=X) w ticks ∧ w.Indexed before ∧ before≤f+g := by
  by_cases eq : d=e
  · subst d
    exact ⟨_,b.model,1,f,.same,created.main,Nat.le_add_right ..⟩
  have other : d=(!e) := by revert eq;cases d <;> cases e <;> decide
  subst d
  exact ⟨_,z,17,g,Select.swap (w:=b.result.state) (n:=16) created.opposite,created.other,Nat.le_add_left ..⟩

def firstRate (csp : ℕ) := 17+linkedRate csp

def firstPeak (csp : ℕ) := 284+16*17+linkedPeak csp

structure FirstReturn (created : PairBuild b z time f g) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) {X : Finset Point}
    (w : Model I d X) (ans : CallResult (Model (I.replace d p L) d X)) (work after : ℕ) : Prop where
  run : ∃t k n,Select b.result.state d w t ∧ w.Indexed n ∧
    LinkedReturn w p L reuse csp n ans k after ∧ work=t+k
  correct : Returned w L csp ans
  ready : ans.state.Indexed after
  report : ans.output=(I.report (I.replace d p L)).map ans.state.loc
  stable : ∀q∈I.points,q∈(I.replace d p L).points → ans.state.loc q=b.model.loc q
  bound : work+ans.state.linkedPhi csp after ≤
    b.model.linkedPhi csp (f+g)+firstRate csp*(1+L.length+ans.output.length)
  scratch : b.model.linkedSize+z.linkedSize+ans.peak+w.linkedSize+ans.state.linkedSize+16*work ≤
    firstPeak csp*(1+I.left.length+I.right.length+L.length)
  size : ans.state.linkedSize≤142*(1+(I.replace d p L).left.length+(I.replace d p L).right.length)

private theorem firstBound {t k n m h i u v a r : ℕ} (small : t≤17) (budget : h ≤ i)
    (saved : u≤v) (paid : k+a≤6000*u+h+r*(1+n+m)) :
    t+k+a≤6000*v+i+(17+r)*(1+n+m) := by
  rw [Nat.add_mul 17]
  omega

private theorem firstSpace {t k n m l r x y a c q : ℕ} (small : t≤17)
    (old : x+y≤284*(1+n+m)) (new_ : a+c+q+16*k≤r*(1+n+m+l)) :
    x+y+a+c+q+16*(t+k)≤(284+16*17+r)*(1+n+m+l) := by
  rw [Nat.add_mul (284+_)]
  omega

theorem PairBuild.replace (created : PairBuild b z time f g) (legal : changes_)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : Startup.Inside I d p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf b.model.source.A b.model.source.B).owns I q i)
    (large : 125≤csp) :
    ∃X w ans work after, FirstReturn (d:=d) (X:=X) created p L reuse csp w ans work after := by
  obtain ⟨X,w,t,n,sel,held,small⟩ := created.select d
  obtain ⟨ok,source,same,phi,cap⟩ := sel.correct created.valid.valid
  change w.source=b.model.source at source
  change w.loc=b.model.loc at same
  rw [←source] at policy
  obtain ⟨ans,k,m,res⟩ := ok.advance held legal gp gp' ex ex' (ok.in_range inside) policy large
  exact ⟨X,w,ans,t+k,m,⟨t,k,n,sel,held,res,rfl⟩,res.correct,res.ready,res.correct.report,
    fun q h h' => (res.correct.preserved q h h').trans (congrFun same _),
    firstBound cap small (phi csp) res.time,firstSpace cap created.resident res.scratch,res.size⟩

end Direct
end DCH.Merger.Physical.PaperReplace
