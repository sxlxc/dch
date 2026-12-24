module

public import DCH.Merger.CreateTapeCoverage
public import DCH.Merger.Machine.CreateTapeJobs
import Mathlib.Tactic

/-! Interpret parallel writes as label fields on a single ordered clipped chain. The untouched intervals retain their old fields, and every touched interval has exactly the payloads of its returned strip. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open MarkerGap
open ShortcutGuardScan (Ordered CutHits)
variable {links : CutGuard → ShortcutRuns.Links} {fetch : CutGuard → Point → EdgeNames}

variable {S : Finset Point} {E : Finset Point} {Z : Set ℝ} {a b x : ℝ} {gs : List (MarkerGap S T H)}
  {l cs r fresh : List CutGuard} {o : CreateShortcuts.Result} {edge current : Fields}
  {job : Job} {patch : CutPatch} {N : Finset Shortcut}
open Tape

variable {js : List Job} {strips : List Strip} {ps' : List CutPatch}

variable {after : Point → EdgeNames}

theorem WrittenAll.inverse (done : WrittenAll xs T N js strips) {w} (m : w∈strips) :
    ∃j∈js,Written xs T N j.lo j.hi w := by
  unfold WrittenAll at done
  induction done with
  | nil => cases m
  | @cons j z js zs here _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨j,List.mem_cons_self,here⟩
    obtain ⟨v,mv,read⟩ := ih m
    exact ⟨v,List.mem_cons_of_mem j mv,read⟩

def Copied (get after : Point → EdgeNames) (js : List Job) (strips : List Strip) :=
  (∀p : Point,OffJobs js p.1 → after p=get p) ∧ ∀w∈strips,w.rows.map after=w.tags

theorem WrittenAll.copy (done : WrittenAll xs T N js strips) (order : OrderedJobs js)
    (get : Point → EdgeNames) : ∃after,Copied get after js strips := by
  unfold WrittenAll at done
  induction done with
  | nil => exact ⟨get,fun _ _ => rfl,by simp⟩
  | @cons j w js ws local_ rest ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨later,untouched,writes⟩ := ih tail
    have sort : sortedView w.rows := by rw [local_.exactRows];exact (upperChain_increasing _).filter _
    obtain ⟨here,fields,_⟩ := tags sort local_.labelled
    let next := fun p : Point => if p.1∈Ioo j.lo j.hi then here p else later p
    refine ⟨next,?_,?_⟩
    · intro v off
      exact (ite_eq_right (off _ List.mem_cons_self)).trans (untouched _ (fun q m => off _ (.tail _ m)))
    · intro z m
      rcases List.mem_cons.mp m with rfl|m
      · refine (List.map_congr_left (g:=here) ?_).trans fields
        intro u mu
        rw [local_.exactRows] at mu
        exact ite_eq_left (inner_iff.mp mu).2
      · refine (List.map_congr_left (g:=later) ?_).trans (writes z m)
        intro u mu
        obtain ⟨k,mk,written⟩ := WrittenAll.inverse rest m
        rw [written.exactRows] at mu
        have late := (before k mk).trans_lt (inner_iff.mp mu).2.1
        exact ite_eq_right (fun h => late.asymm h.2)

structure Pasted (xs : List Cell) (T : Finset Point) (H N : Finset Shortcut)
    (get after : Point → EdgeNames) (js : List Job) (strips : List Strip) : Prop where
  boundary : ∀x,OffJobs js x → ∀p : Point,p.1=x → (p∈ClippedChain T H ↔ p∈ClippedChain T N)
  order : OrderedJobs js
  positions : WrittenAll xs T N js strips
  fields : Copied get after js strips
  ready : ∀p∈UpperChain (discretize T N),NamesAt xs p (after p)

theorem WrittenAll.paste (done : WrittenAll xs T N js strips) (order : OrderedJobs js)
    (off : ∀x,OffJobs js x → Agrees T H N x)
    (start : ∀p∈UpperChain (discretize T H),NamesAt xs p (get p)) :
    ∃after,Pasted xs T H N get after js strips := by
  obtain ⟨after,stored⟩ := done.copy order get
  refine ⟨after,fun x h => (off x h).vertices,order,done,stored,?_⟩
  intro u mu
  have actual : u∈ClippedChain T N := by
    simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain] using mu
  by_cases free : OffJobs js u.1
  · rw [stored.1 _ free]
    apply start
    simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain] using
      ((off _ free).vertices u rfl).mpr actual
  unfold OffJobs at free
  push Not at free
  obtain ⟨j,mj,inside⟩ := free
  obtain ⟨w,mw,read⟩ := done.member mj
  have sort : sortedView w.rows := by rw [read.exactRows];exact (upperChain_increasing _).filter _
  obtain ⟨labels,tag⟩ := tags sort read.labelled
  have hit : u∈w.rows := by rw [read.exactRows];exact inner_iff.mpr ⟨actual,inside⟩
  have field := List.map_eq_map_iff.mp ((stored.2 _ mw).trans tag.fields.symm) u hit
  rw [field]
  exact tag.matchesAt _ hit

end ClipAccess

end DCH.Merger.Physical.PaperReplace
