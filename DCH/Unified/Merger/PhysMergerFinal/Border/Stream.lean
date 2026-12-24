module
public import DCH.Unified.Merger.PhysMergerFinal.Border.UniqueLane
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


variable {us xs' : List SiteData} {hist : List (Bool × SiteData)}
  {own : SpliceView.AnchorOwners view}

theorem right_unique (a : List (Exchange.Record tab T H)) {ys : List SiteData}
    (one : List.Forall₂ (History.Corresponds τ) a xs') (two : List.Forall₂ (History.Corresponds τ) a ys)
    (sub : xs' ⊆ ss) (incl : ys ⊆ ss)
    (unique : ∀ p : SiteEnd S T H, ∀ u ∈ ss, ∀ v ∈ ss, u.lo.matches τ false p →
      v.lo.matches τ false p → u = v) : xs' = ys := by
  induction one generalizing ys with
  | nil => cases two; rfl
  | cons hd _ ih =>
    cases two with
    | cons hi rest =>
      exact congrArg₂ List.cons
        (unique _ _ (sub List.mem_cons_self) _ (incl List.mem_cons_self) hd.low hi.low)
        (ih rest (fun _ m => sub (.tail _ m)) (fun _ m => incl (.tail _ m)))

theorem left_alignment (cells : Historical.Sites tab oldP oldQ)
    (al : List.Forall₂ (HistoricalRow τ view R) cells.bands hist) :
    List.Forall₂ (History.Corresponds τ) (Exchange.inside cells) (stream false hist) := by
  induction cells generalizing hist with
  | done => cases al; exact .nil
  | step cell _ ih =>
    cases al with
    | @cons _ row _ body head later =>
      rcases row with ⟨_|_,z⟩ <;> cases cell <;> try contradiction
      · exact .cons ⟨head.1,head.2.1,head.2.2⟩ (ih later)
      · exact ih (hist:=body) later

theorem left_split (w : History.Guarded τ S V T H R ss us view left right own)
    (al : List.Forall₂ (HistoricalRow τ view R) w.faces.part.live.bands hist)
    (sub : stream false hist ⊆ ss) :
    ∃ pre post, ss = pre ++ (stream false hist ++ post) ∧
      List.Forall₂ (History.Corresponds τ) (Exchange.inside w.faces.part.before) pre ∧
      List.Forall₂ (History.Corresponds τ) (Exchange.inside w.faces.part.after) post := by
  obtain ⟨pre,live,post,eq,front,mid,back⟩ := w.live_rows
  have eq' := right_unique _ (left_alignment _ al) mid sub
    (by intro y my;rw [eq];simp [my])
    (located w.facts.oldGP w.facts.oldDis (inside_order _).1 w.pair.ordinary)
  exact ⟨pre,post,by rw [eq',eq],front,back⟩

theorem guarded_retype (w : History.Guarded τ S V T H R ss us view left right own) :
    Retype S V T H view left right := by
  let f := w.facts
  have opp : Contact.Opposite S V V := ⟨f.oldGP,f.oldDis,upperVertices_subset _⟩
  exact ⟨f.valid,f.west,f.east,f.shrink,fun e =>
    opp.miss e (Contact.raw_height f.cuts w.pair.strip.forward e (w.pair.range e))⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
