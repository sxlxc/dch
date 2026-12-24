module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Stream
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


variable {us : List SiteData} {hist : List (Bool × SiteData)}
  {own : SpliceView.AnchorOwners view}

theorem right_alignment {bands : List (SiteBand S V H)}
    (op : Opposite (K:=R) oldTab bands)
    (al : List.Forall₂ (HistoricalRow τ view R) bands hist) :
    List.Forall₂ (History.Corresponds τ) (Exchange.outside op) (stream true hist) := by
  induction op generalizing hist with
  | done => cases al; exact .nil
  | forward p q t ih =>
    cases al with
    | @cons _ row _ body head later =>
      rcases row with ⟨_|_,z⟩ <;> try contradiction
      exact ih (hist:=body) later
  | reverse e f a b low high cells t ih =>
    cases al with
    | @cons _ row _ body head later =>
      rcases row with ⟨_|_,z⟩ <;> try contradiction
      obtain ⟨i,j,lo,hi,span,l,h,nil⟩ := head
      have one : SiteEnd.equality i = SiteEnd.equality a :=
        SiteEnd.column_injective (congrArg Prod.fst (lo.trans low.symm))
      have two : SiteEnd.equality j = SiteEnd.equality b :=
        SiteEnd.column_injective (congrArg Prod.fst (hi.trans high.symm))
      obtain rfl := SiteEnd.equality.inj one
      obtain rfl := SiteEnd.equality.inj two
      obtain ⟨c,eq⟩ := span.singleton cells
      rw [Exchange.outside,eq,List.singleton_append]
      refine .cons ⟨l,h,?_⟩ (ih (hist:=body) later)
      rw [nil,List.map_nil]
      symm
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨vert,test⟩ := List.mem_filter.mp hx
      exact span.empty _ (mem_upperChain.mp vert) (of_decide_eq_true test)

theorem right_order (pair : History.Pair τ S V H R ss us) :
    Increasing (Exchange.outside pair.back) := by
  obtain ⟨rev,_,swap⟩ := Exchange.turn pair.strip.toGeometry pair.archive pair.back
    pair.strip.lo pair.strip.hi
  have ord := (inside_order rev).1
  rw [swap.forward,Increasing,List.pairwise_map] at ord
  exact ord

local notation "oldRows" => storedRows (UpperChain V) rfl

theorem right_split (w : History.Guarded τ S V T H R ss us view left right own)
    (al : List.Forall₂ (HistoricalRow τ view R) w.faces.part.live.bands hist)
    (sub : stream true hist ⊆ us) :
    ∃ (head : Opposite (K:=R) oldRows w.faces.part.before.bands)
      (mid : Opposite (K:=R) oldRows w.faces.part.live.bands)
      (last : Opposite (K:=R) oldRows w.faces.part.after.bands),
      outside w.pair.back = outside head ++ (outside mid ++ outside last) ∧
      ∃ pre post, us = pre ++ (stream true hist ++ post) ∧
        List.Forall₂ (History.Corresponds τ) (outside head) pre ∧
        List.Forall₂ (History.Corresponds τ) (outside mid) (stream true hist) ∧
        List.Forall₂ (History.Corresponds τ) (outside last) post := by
  obtain ⟨a,b,c,blocks,pre,live,post,eq,front,mid,back⟩ := opposite_rows w
  have gp : GeneralPosition (V ∪ S : Finset Point) := by rw [Finset.union_comm];exact w.facts.oldGP
  have now := right_alignment b al
  have eq' := right_unique _ now mid sub (by intro y my;rw [eq];simp [my])
    (located gp w.facts.oldDis.symm (right_order _) w.pair.opposite)
  exact ⟨a,b,c,blocks,pre,post,by rw [eq',eq],front,now,back⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
