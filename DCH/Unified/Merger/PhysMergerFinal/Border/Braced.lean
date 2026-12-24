module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Pair
public import DCH.Merger.ExchangeAnchors
public import DCH.Unified.Merger.TwoPhaseEngine.RecoveredMargin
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


variable {G' : Finset Shortcut} {bands : List (SiteBand T S G')}
  {α β : ℝ} {m₀ : HeldSegment T H tab}


open Exchange Historical
variable {pieces : List (HeldSegment T H tab)} {sites : List SiteData}
  {cs : HeldSites tab p q}


open Seeding
local notation "bandsST" => realBands (UpperChain S) (UpperChain T)
variable {e f : EdgeEquality S T H} {i₀ j₀ : EdgeEquality T S G'}
  {table : CandidateTable T}

theorem of_braced {start stop : SiteEnd S T H} {ss us : List SiteData}
    (held : Braced start stop G')
    (archive : Historical.Sites (storedRows (UpperChain S) rfl) start stop)
    (op : Opposite (K:=G') (storedRows (UpperChain T) rfl) archive.bands)
    (fw : List.Forall₂ (History.Corresponds τ) (Exchange.inside archive) ss)
    (bw : List.Forall₂ (History.Corresponds τ) (outside op) us) :
    Nonempty (History.Pair τ S T H G' ss us) := by
  obtain ⟨a,b,i,j,rfl,rfl,strip,one,two⟩ := held
  exact ⟨⟨a,b,i,j,strip,one,two,archive,op,fw,bw⟩⟩

open ArchiveWindow Second
variable {scan : StageSource root I J K G side flip pt xs base}
  {ctx : Slab τ scan} {raw : List (Bands τ scan)}
  {rows : CandidateTable ((painted τ J G).side side).toFinset}
  {core : Opposite (K:=scan.x.family τ (!side)) rows (interiorBands raw)} {credit : ℕ}

theorem braced (win : Second.Flanks ctx raw core credit) :
    Braced win.start win.stop_ (scan.x.family τ (!side)) := by
  let pair := ctx.w.pair
  have ready : Braced (.equality pair.e) (.equality pair.f) (scan.x.family τ (!side)) :=
    ⟨pair.e,pair.f,pair.i,pair.j,rfl,rfl,pair.strip,pair.range,pair.reverseRange⟩
  have rev := ctx.fr
  exact ready.anchored ⟨rev.gp,rev.dis,
    fun c m => (rev.cuts c m).shrink Set.Subset.rfl rev.shrink,
    fun c m => (rev.rev c m).shrink rev.shrink Set.Subset.rfl⟩
    rev.edit rev.left rev.right win.source.1 win.source.2 rev.low.1 rev.high.2

theorem restore_pair {A : Inputs} {x : Data} {d : Bool}
    (frame : History.Paired τ A x d)
    (l : A.side (!d) = UpperChain (A.side (!d)).toFinset)
    (r : A.side d = UpperChain (A.side d).toFinset) :
    ∀ b, Certified τ (A.side b) (A.side (!b)) (x.family τ (!b)) (History.plain x b) := by
  obtain ⟨w⟩ := frame
  have both := pair_history l r w
  intro b
  by_cases eq : b = d
  · subst b
    exact both.2
  have eq : b = !d := by cases b <;> cases d <;> first | rfl | contradiction
  rw [eq,Bool.not_not]
  exact both.1

end DCH.Unified.Merger.PhysMergerFinal.Border
