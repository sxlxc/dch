module

public import DCH.Merger.CreateTapeCoverage
public import DCH.Merger.Machine.CreateTapeCharge
import Mathlib.Tactic

/-! Rebuild the labelled rows at a visited job. Agreement transports the ordered result to the final family even when another job changes a cut elsewhere. -/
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

def inner (T : Finset Point) (H : Finset Shortcut) (a b : ℝ) :=
  interiorRows a b (UpperChain (discretize T H))

theorem inner_iff :
    p∈inner T H a b ↔ p∈ClippedChain T H ∧ p.1∈Ioo a b := by
  simp only [inner,interiorRows,List.mem_filter,mem_upperChain,upperVertices,discretize_exact,
    ClippedChain,decide_eq_true_iff]

theorem same_points {us vs : List Point} (left : Sorted us) (right : Sorted vs)
    (mem : ∀p,p∈us ↔ p∈vs) : us=vs := by
  have nd {L} (s : Sorted L) : L.Nodup := s.imp (fun h e => h.ne (congrArg Prod.fst e))
  exact ((List.perm_ext_iff_of_nodup (nd left) (nd right)).mpr mem).eq_of_pairwise
    (fun _ _ _ _ h l => (h.asymm l).elim) left right

theorem Written.agree {strip : Strip} (ready : Written xs T H a b strip)
    (eq : ∀x∈Icc a b,Agrees T H N x) : Written xs T N a b strip := by
  refine ⟨ready.exactRows.trans (same_points ((upperChain_increasing _).filter _)
    ((upperChain_increasing _).filter _) ?_),ready.labelled⟩
  intro z
  change z∈inner T H a b ↔ z∈inner T N a b
  rw [inner_iff,inner_iff]
  exact and_congr_left fun pos => (eq _ (Ioo_subset_Icc_self pos)).vertices z rfl

structure Reader (xs : List Cell) (heap : Storage) (root : ℕ) (T : Finset Point) (H : Finset Shortcut)
    (old : List CutGuard) (get : Point → EdgeNames) : Prop where
  index : Extents T H old
  path : Thread heap root xs
  points : xs.map Cell.point=UpperChain T
  active : ∀k∈H,k.effective T
  names : ∀p∈UpperChain (discretize T H),NamesAt xs p (get p)

theorem Reader.redraw (data : Reader xs heap root T H old get)
    (result : Renewed Z E gs l cs r (o,fresh)) (plan : MarkerSchedule Z a b E gs)
    (w : CreateShortcuts.Window a b l cs r) (split : old=l++cs++r)
    (cover : CoversCuts T H a b Z) (cur : Reestablish.Cursor (UpperChain (discretize T H)) x)
    (pos : x∈Icc a b) :
    let ps := (cur.collect a b).middle
    let out := ClipAccess.redraw heap root get a b ps cs fresh
    Written xs T (wings l r ∪ o.family) a b out.ret ∧
    out.time≤624*ps.length+696*cs.length+392*fresh.length+60 := by
  subst old
  have tag : Tags xs (UpperChain (discretize T H)) ((UpperChain (discretize T H)).map get) get :=
    ⟨rfl,data.names⟩
  have table := tag.jump_table data.path data.points rfl data.index data.active data.index.separate
  obtain ⟨ord,scan,_⟩ := cursor_read cur pos
  obtain ⟨P,Q,cut,_⟩ := cur.collect_spec pos (upperChain_increasing _)
  have names (q) (m : q∈(cur.collect a b).middle) :=
    data.names q (cut.symm ▸ List.mem_append_left Q (List.mem_append_right P m))
  obtain ⟨written,_,paid⟩ := redraw_correct result plan w data.index cover table
    (fun _ m _ h => tag.jump_names data.path data.points rfl data.index data.active m h) ord scan names
  exact ⟨written,paid⟩

def writeJob (heap : Storage) (root : ℕ) (get : Point → EdgeNames) (j : Job) (p : CutPatch) :=
  redraw heap root get j.lo j.hi j.buf.middle p.old p.fresh

theorem Reader.write_one (data : Reader xs heap root T H old get)
    (cover : CoversCuts T H job.lo job.hi Z) (ok : job.Valid S T H E Z)
    (done : job.ProtectedBy S T H N E Z old patch) :
    let out := writeJob heap root get job patch
    Written xs T N job.lo job.hi out.ret ∧
    out.time≤624*job.buf.middle.length+696*patch.old.length+392*patch.fresh.length+60 := by
  obtain ⟨_,cur,pos,buf⟩ := ok.scan
  obtain ⟨_,_,_,_,_,split,w,plan,_,_,built,stable⟩ := done
  obtain ⟨local_,bill⟩ := data.redraw built plan w split cover cur pos
  simp only [writeJob,buf]
  exact ⟨local_.agree stable,bill⟩

end ClipAccess

end DCH.Merger.Physical.PaperReplace
