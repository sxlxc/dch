module

public import DCH.Unified.Merger.GuardWindow.Bounds
public import DCH.Unified.Merger.GuardWindow.Directory
public import DCH.Unified.Merger.GuardWindow.Sites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


open Budget
open Set Overlay Historical GuardIndex
variable {S V T : Finset Point} {G : Finset Shortcut} {v : SpliceView}
local notation "Cert" => PointCertificate S V G
local notation "Eqn" => EdgeEquality S V G
local notation "End" => SiteEnd S V G
variable {Q : Finset (PointCertificate S V G)} {X : Finset (EdgeEquality S V G)}

variable {tab : CandidateTable S} {a b : SiteEnd S V G} {archive : Sites tab a b}
    {loc : SiteEnd S V G → ℕ} {h : Rows 10}

def AnchorOrEdge (archive : Sites tab a b) (h : Rows 10) (loc : End → ℕ)
    (d : Bool) (center : ℝ) (w : Word) : Option Point → Prop
  | none => w = .nil
  | some x => Anchor archive h loc d x.1 center w

theorem dispatch {x : Option Point} {d center w}
    (arg : AnchorOrEdge archive h loc d center w x)
    (apart : (archive.certs : Set Cert).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn V G (GuardIndex.fields archive.certs archive.equalities)
      (forwardZone S V G)) :
    ∃ p, Incident h d w (GuardSeek.markWord loc p) ∧ Gate d archive.certs archive.equalities center x p := by
  cases x with
  | none =>
    change w = .nil at arg
    exact ⟨none,arg.symm ▸ Incident.exterior,.edge⟩
  | some x =>
    obtain ⟨p,r,g,_⟩ := Anchor.route arg apart spaced
    exact ⟨some p,r,.hit g⟩

theorem ordered (s : Sites tab a b) :
    (a::s.records).Pairwise (fun x y => x.point.1 < y.point.1) := by
  induction s with
  | done => simp [Sites.records]
  | step cell tail ih =>
    exact List.pairwise_cons.mpr ⟨fun _ m =>
      (List.mem_cons.mp m).elim (fun e => e.symm ▸ cell.width)
        (fun t => cell.width.trans (tail.record_range _ t).1),ih⟩

theorem contiguous {xs : List End} (sort : xs.Pairwise (fun x y => x.point.1 < y.point.1))
    (p q : Option End) : List.IsInfix (segment xs p q) xs := by
  let test := fun z => decide (within false p z ∧ within true q z)
  have head (ys : List End) (ord : ys.Pairwise (fun x y => x.point.1 < y.point.1))
      (above : ∀ z ∈ ys, within false p z) : ∃ post, ys.filter test ++ post = ys := by
    induction ys with
    | nil => exact ⟨[],rfl⟩
    | cons y ys ih =>
      obtain ⟨lt,tail⟩ := List.pairwise_cons.mp ord
      by_cases m : within true q y
      · obtain ⟨post,eq⟩ := ih tail (fun _ k => above _ (.tail _ k))
        refine ⟨post,?_⟩
        rw [List.filter_cons_of_pos (show test y = true from decide_eq_true ⟨above _ List.mem_cons_self,m⟩),
          List.cons_append,eq]
      have no (z) (hz : z ∈ y::ys) : test z = false := by
        apply decide_eq_false
        intro eq
        have le : y.point.1 ≤ z.point.1 :=
          (List.mem_cons.mp hz).elim (fun e => e ▸ le_rfl) (fun k => (lt _ k).le)
        exact m (fun u hu => (eq.2 u hu).trans (neg_le_neg le))
      exact ⟨y::ys,by rw [List.filter_eq_nil_iff.mpr (fun z hz => by simp [no z hz]),List.nil_append]⟩
  change List.IsInfix (xs.filter test) xs
  induction xs with
  | nil => exact ⟨[],[],rfl⟩
  | cons x xs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp sort
    by_cases m : within false p x
    · obtain ⟨post,eq⟩ := head _ sort (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|k
        · exact m
        exact fun u hu => (m u hu).trans (lt _ k).le)
      exact ⟨[],post,eq⟩
    obtain ⟨pre,post,eq⟩ := ih tail
    refine ⟨x::pre,post,?_⟩
    rw [List.filter_cons_of_neg (show ¬test x = true from fun e => m (of_decide_eq_true e).1),
      List.cons_append,List.cons_append,eq]

end DCH.Unified.Merger.GuardWindow
