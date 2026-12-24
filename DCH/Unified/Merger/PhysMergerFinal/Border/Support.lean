module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Execute
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Access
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
local notation "rev" => job.x.family τ (!side)

/-- Only lane nodes, caches and the surviving cut records are read by the
two outer probes. Old site rows can be removed before either probe. -/
structure Support (x : Data) (old h : Heap) : Prop where
  loc : ∀ d, ∀ v ∈ x.lane d, h.lookup v.addr = old.lookup v.addr
  cache : ∀ d, ∀ v ∈ x.lane d, h.lookup v.cache = old.lookup v.cache
  cut : ∀ d, ∀ c ∈ x.cuts d, ∀ k ∈ c.ids, h.lookup k = old.lookup k

variable {g : Heap}

theorem Support.pins (ok : Support x g h) (orig : SpineFront.SurvivingCutPins x g) :
    SpineFront.SurvivingCutPins x h := by
  intro d c m
  obtain ⟨⟨l,r⟩,u,w,br,⟨_,_,lu,lw,ua,wb⟩,_,lk,fields⟩ := orig d c m
  exact ⟨⟨(ok.cut d c m _ (by simp [Cut.ids])).trans l,
    (ok.cut d c m _ (by simp [Cut.ids])).trans r⟩,u,w,br,
    ⟨_,_,(ok.cache d u br.left).trans lu,(ok.cache d w br.right).trans lw,ua,wb⟩,
    _,(ok.cut d c m _ (by simp [Cut.ids])).trans lk,fields⟩

theorem Support.lanes (ok : Support x g h) (d : Bool)
    (orig : SpineFront.LaneRows g d (x.lane d)) :
    SpineFront.LaneRows h d (x.lane d) := by
  refine ⟨orig.unique,?_⟩
  intro i hi
  obtain ⟨side,base,⟨_,lk,fields⟩,_,rd,cache⟩ := orig.cells i hi
  exact ⟨side,base,⟨_,(ok.loc d _ (List.getElem_mem hi)).trans lk,fields⟩,
    _,(ok.cache d _ (List.getElem_mem hi)).trans rd,cache⟩

theorem Support.pin (ok : Support x g h) (pin : PinnedLane x g sd) :
    PinnedLane x h sd := by
  refine ⟨?_,?_,ok.pins pin.pins,pin.owner⟩
  · intro pre z post eq
    obtain ⟨_,lk,rest⟩ := pin.links pre z post eq
    exact ⟨_,(ok.loc sd z (by simp [eq])).trans lk,rest⟩
  intro z m
  obtain ⟨_,lk,rest⟩ := pin.caches z m
  exact ⟨_,(ok.cache sd z m).trans lk,rest⟩

theorem Support.lane (ok : Support x g h) (sd : Bool) :
    ∀ᶠ τ in levels, ∀ {T}, LaneAccess x sd g τ T → LaneAccess x sd h τ T := by
  filter_upwards [Access.simultaneous h (x.lane sd)] with τ accurate
  intro T lane
  refine ⟨lane.chain,ok.pin lane.pin,?_,accurate⟩
  intro z m
  obtain ⟨_,lk,data⟩ := lane.cache z m
  exact ⟨_,(ok.cache sd z m).trans lk,data⟩

theorem physical (ok : Support job.data job.ext h) (d : Bool) :
    TwoPhaseEngine.Cursor.Physical job.data h d :=
  ⟨ok.lanes d (job.post.lanes d),ok.pins job.post.pins,job.post.targets d⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
