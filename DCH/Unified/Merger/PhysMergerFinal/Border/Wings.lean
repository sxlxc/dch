module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Retype
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


open Historical Exchange
variable {V : Finset Point} {view : SpliceView} {left right : Point}
  {oldP oldQ : SiteEnd S V H} {ss : List SiteData}
local notation "Prior" => SiteEnd S V H


open GuardIndex ArchiveWindow
variable {oldA oldB : SiteEnd S V H} {all : Historical.Sites tab oldA oldB}
  {part : all.Local oldP oldQ}
  {R : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=R) oldTab all.bands}
  {sites : Historical.Sites tab p q} {written : ℕ}
  {prefix_ middle suffix_ : List SiteData}


theorem part_append {r : SiteEnd S T H} (one : Historical.Sites tab p q)
    (two : Historical.Sites tab q r) :
    Exchange.inside (one.append two) = Exchange.inside one ++ Exchange.inside two := by
  induction one with
  | done => rfl
  | step cell _ ih =>
    cases cell <;> simp only [Historical.Sites.append,Exchange.inside,List.cons_append,ih]

theorem local_append (part : all.Local oldP oldQ) :
    Exchange.inside all = Exchange.inside part.before ++
      (Exchange.inside part.live ++ Exchange.inside part.after) := by
  exact (congrArg Exchange.inside part.same).trans (by rw [part_append,part_append])

theorem fringes (w : Expanded part) :
    Exchange.inside part.before = Exchange.inside w.front ∧
    Exchange.inside part.after = Exchange.inside w.back := by
  rw [w.prefix_eq,w.suffix_eq,part_append,part_append]
  have clear {a b : Prior} (u : Historical.Margin a b) : Exchange.inside (u.sites tab) = [] := by
    cases u <;> rfl
  rw [clear,clear,List.append_nil,List.nil_append]
  exact ⟨rfl,rfl⟩

theorem guards (fr : FringeInput part prior view left right T)
    (w : Expanded part) (lo : w.low.point.1 < left.1) (hi : right.1 < w.high.point.1) :
    w.low.toRight.1 ≤ left.1 ∧ right.1 ≤ w.high.toLeft.1 := by
  constructor
  · have far {u : Prior} (m : Historical.Margin u oldP) (lt : u.point.1 < left.1) :
        u.toRight.1 ≤ left.1 := by
      cases m with
      | same => exact (fr.first.guardCase.resolve_right lt.not_ge).2.1
      | inverted => exact lt.le
    exact far w.left lo
  · have far {u : Prior} (m : Historical.Margin oldQ u) (lt : right.1 < u.point.1) :
        right.1 ≤ u.toLeft.1 := by
      cases m with
      | same => exact neg_le_neg_iff.mp (fr.last.guardCase.resolve_right (neg_lt_neg lt).not_ge).2.1
      | inverted => exact lt.le
    exact far w.right hi

theorem wings (a₀ : Retype S V T H view left right)
    (fr : FringeInput part prior view left right T) (w : ArchivePatch part sites written)
    (lo : w.old.low.point.1 < left.1) (hi : right.1 < w.old.high.point.1)
    (before : List.Forall₂ (History.Corresponds τ) (Exchange.inside part.before) prefix_)
    (after : List.Forall₂ (History.Corresponds τ) (Exchange.inside part.after) suffix_) :
    List.Forall₂ (History.Corresponds τ) (Exchange.inside w.window.before) prefix_ ∧
    List.Forall₂ (History.Corresponds τ) (Exchange.inside w.window.after) suffix_ := by
  have stable := w.old.localPart.stable_wings fr.edit fr.left fr.right fr.oldGP fr.oldDis fr.apart
  obtain ⟨l,r⟩ := guards fr w.old lo hi
  rw [(fringes w.old).1] at before
  rw [(fringes w.old).2] at after
  refine ⟨a₀.preserve _ _ w.initial w.prefixKeys (stable.1 l) ?_ before,
    a₀.preserve _ _ w.highOwner w.suffixKeys (stable.2 r) ?_ after⟩
  · intro z m
    left
    rcases List.mem_cons.mp m with rfl|m
    · exact w.old.front.order.trans_lt lo
    exact (w.old.front.record_range z m).2.trans_lt lo
  intro z m
  right
  rcases List.mem_cons.mp m with rfl|m
  · exact hi
  exact hi.trans (w.old.back.record_range z m).1

end DCH.Unified.Merger.PhysMergerFinal.Border
