module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReady
import Mathlib.Tactic

/-! Build the middle packet from live scalar fields and join it to the exposed splitters. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open GuardIndex Reestablish
variable {read : GuardAccess}
  {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
  (plan : Plan d us vs m)

open Launch (oldOuter)
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x
local notation "slabLeft" => first.pass.ctx.w.faces.p.point
local notation "slabRight" => first.pass.ctx.w.faces.q.point
local notation "chain" => UpperChain (discretize (oldInner job τ) (job.x.family τ (!b)))
local notation "count" => DCH.Merger.closedColumns
local notation "lowCell" => LowSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabLeft plan.wing.pre
local notation "highCell" => HighSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabRight plan.wing.post

variable (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
  (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))

local notation "endpoint" => Second.endpoints first.pass.ctx.toSlab (Reverse.bands first)
local notation "bands" => SiteBand.fuse (Reverse.bands first)

open MergerCharges Set
variable {l' r' c' e' : ℝ} {v : Point}

local notation "oldTip" => SiteEnd (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTip" => SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newEq" => EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTable" => Reverse.table job τ

local notation "loX" => Prod.fst (job.lo.eval τ)
local notation "hiX" => Prod.fst (job.hi.eval τ)
local notation "newVertex" => PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))


variable {x w z : SiteData} {rows : List Loc} {l₁ l₂ : newTip}

open CertRefine

namespace Arc
open Border PacketSite SplitterFast Splitter
open FingerTree24Mut (Step)
open FingerTree24SplitJoin (Rep)
variable {st : ArchivePath.State} {base g : Heap} {left right : Bool}

theorem lift {a b : Heap} {stop first : Word} (pass : Candidate.Segment a stop first rows)
    (inc : Contains a b) : Candidate.Segment b stop first rows := by
  induction pass with
  | done => exact .done
  | step ne lk pre pt cache _ ih =>
    obtain ⟨r,m,i⟩ := cache
    exact .step ne (inc _ _ lk) pre pt ⟨r,inc _ _ m,i⟩ ih

/-- The arc splitters contain only real points. A cache can already carry
a live pin, so read just its first scalar field. -/
def attach : Routine 124 10 := .seq 8 (Candidate.collect.bank 92)
  (.seq 8 (restoreRoots.toRoutine 8) (fastSplitter.join.bank 92))

theorem attach_runs {a b : Heap} {xs ys : List (ℝ × Word)} {m n : ℕ}
    (path : Candidate.Segment st.heap (st.reg 1) (st.reg 0) rows.reverse)
    (west : Rep (st.reg 37) (st.reg 38) (st.reg 39) xs m a)
    (east : Rep (st.reg 40) (st.reg 41) (st.reg 42) ys n b)
    (part : Split st.heap (a ∪ b) base) (dis : a.Disjoint b)
    (ord : ((xs ++ rows.map Candidate.entry ++ ys).map Prod.fst).Pairwise (· < ·)) :
    ∃ t g p work, attach.Runs st t work (max (st.size+rows.length)
        (base.keys.card + fastSplitter.C*(1+xs.length+rows.length+ys.length))) ∧
      Split t.heap g base ∧ fastSplitter.closed (t.reg 0) _
        (SplitterIO.joined xs (rows.map Candidate.entry) ys) p g ∧
      work+p ≤ fastSplitter.openPhi xs m + fastSplitter.openPhi ys n +
        (fastSplitter.C+78)*(1+rows.length) := by
  obtain ⟨u,mid,run,pkt,hd,eq⟩ :=
    Candidate.collect_runs (s:=st.base (R:=32) (K:=92)) path
  rw [List.reverse_reverse] at eq
  have len : mid.length = rows.length := by simpa [Splitter.values] using congrArg List.length eq
  rw [List.length_reverse] at run
  have one := Candidate.collect.bank_runs (st.extra (R:=32) (K:=92)) run
  rw [Store.extend_base] at one
  obtain ⟨v,ev,hp,ptr,i,j,k,l,m',n'⟩ := restore_exec (u.extend (st.extra (R:=32) (K:=92)))
  have two := (Step.sound _ 8 ev).1
  change (restoreRoots.toRoutine 8).Runs _ _ 11 u.size at two
  change Packet st.heap _ _ at pkt
  rw [part.eq] at pkt
  obtain ⟨g,p,sep,sum⟩ := Splitter.Full.peel pkt part.sep
  let t := v.base (R:=32) (K:=92)
  have goL : Rep (v.reg 0) (v.reg 24) (v.reg 25) xs m a := by
    rw [i,j,k];exact west
  have goR : Rep (v.reg 7) (v.reg 8) (v.reg 9) ys n b := by
    rw [l,m',n'];exact east
  rw [←eq] at ord
  obtain ⟨last,phi,after,work,go,heap,apart,closed,paid⟩ := fastSplitter.join_runs t xs ys mid
    a b g base m n goL goR p (ptr.trans hd) (hp.trans sum) dis sep ord
  have call := fastSplitter.join.bank_runs (v.extra (R:=32) (K:=92)) go
  unfold t at call
  rw [Store.extend_base,len] at call
  rw [eq] at closed
  rw [len] at paid
  have base_size : (st.base (R:=32) (K:=92)).size = st.size := rfl
  have limit : u.size ≤ st.size + rows.length := run.output_size
  refine ⟨_,after,phi,_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two call)).mono
    le_rfl (by omega),⟨heap,apart⟩,closed,?_⟩
  rw [Nat.add_mul];omega

def stitch (left right : Bool) : Routine 124 10 := .seq 8 (unwrapPair left right) attach

def site (d : Bool) (x w : SiteData) (rows : List Loc) (h : Word) (k : ℕ) (g : Heap) :=
  Candidate.header d 0 x.lo w.hi (x.inner ++ rows ++ w.inner) h k g

theorem bundle (z : SiteData) (eq : z.keys = Candidate.keys z.inner) :
    z.entries = z.inner.map Candidate.entry := by
  rw [SiteData.entries,eq,Candidate.entries_eq]

theorem stitch_runs (sd : Bool) (L : HasEdge left x) (R : HasEdge right w)
    (sp : Split st.heap x.storage (w.storage ∪ base)) (apart : w.storage.Disjoint base)
    (lo : st.reg 0 = x.handle) (hi : st.reg 32 = w.handle)
    (path : Candidate.Segment base (st.reg 34) (st.reg 33) rows.reverse)
    (west : x.keys = Candidate.keys x.inner)
    (east : w.keys = Candidate.keys w.inner)
    (ord : (Candidate.keys (x.inner ++ rows ++ w.inner)).Pairwise (· < ·)) :
    ∃ t phi g cost, (stitch left right).Runs st t cost (mergePeak st x w rows base) ∧
      let z := site sd x w rows (t.reg 0) phi g
      Split t.heap g base ∧ Border.Joined x w rows z ∧
      cost + siteReserve z ≤ siteReserve x + siteReserve w + allowanceRate*(1+rows.length) := by
  obtain ⟨t,go,prep⟩ := unwrapPair_runs L R sp apart lo hi
  obtain ⟨a,b,m,n,sp',ab,l,r',credit⟩ := prep.trees
  have rd : Candidate.Segment t.heap (t.reg 1) (t.reg 0) rows.reverse := by
    rw [prep.ptr,prep.end_]
    exact lift path (by intro i row lk;rw [sp'.eq];exact TieBookWrapper.rightRead sp'.sep lk)
  have seq : x.entries ++ rows.map Candidate.entry ++ w.entries =
      (x.inner ++ rows ++ w.inner).map Candidate.entry := by
    rw [bundle _ west,bundle _ east,List.map_append,List.map_append]
  have order : ((x.entries ++ rows.map Candidate.entry ++ w.entries).map Prod.fst).Pairwise (· < ·) := by
    rw [seq,List.map_map];exact ord
  obtain ⟨y,g,phi,cost,call,part,closed,fee⟩ :=
    attach_runs rd l r' sp' ab order
  refine ⟨y,phi,g,_,(Routine.seq_runs 8 go call).mono le_rfl ?_,part,?_,?_⟩
  · unfold mergePeak
    have := go.output_size
    omega
  · unfold Border.Joined
    rw [bundle _ (show (site sd x w rows (y.reg 0) phi g).keys =
        Candidate.keys (site sd x w rows (y.reg 0) phi g).inner from rfl)]
    have joined : ∃ c, fastSplitter.closed (y.reg 0)
        (x.entries ++ rows.map Candidate.entry ++ w.entries) c phi g ∧
        c.redEnd.val = x.entries.length + rows.length ∧ c.beforeBlue.val = x.entries.length ∧
        (x.entries ++ rows.map Candidate.entry ++ w.entries).length =
          x.entries.length + rows.length + w.entries.length := by
      exact ⟨_,closed,by simp [SplitterIO.joined],rfl,by simp [Nat.add_assoc]⟩
    rw [seq] at joined
    exact joined
  exact pay_merge (root:=y.reg 0) (r:=0) (g:=g) (fee.trans (Nat.add_le_add_right credit _))

end Arc
end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
