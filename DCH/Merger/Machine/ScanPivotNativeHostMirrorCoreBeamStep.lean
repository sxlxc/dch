module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamFinish
import Mathlib.Tactic

/-! One physical cell of Phase I. The rank at the current station is inherited by the child on the right and each inner sample pays at most two ray probes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}
open Historical
variable {T : Finset Point} {G : Finset Shortcut} {lo hi : ℝ} {next : Word}
local notation "roof_" => UpperChain (discretize T G)
local notation "ray_" => PointCertificate X T G
variable {cert : PointCertificate X T G} {array : AlignedArray (UpperChain (discretize T G)) lo hi}

local notation "initial_" => InitialEnd X T (discretize T G) G
variable {end_ : InitialEnd X T (discretize T G) G}

variable {V : Finset Point} {tab : CandidateTable X}
local notation "prior_" => SiteEnd X V G
local notation "edited_" => Updated T (discretize T G) G
local notation "old_" => PointCertificate X V G
variable {l m n : SiteEnd X V G} {addr : SiteEnd X V G→ℕ}

variable {left right_ : InitialEnd X T (discretize T G) G}
variable {low high prev front tip rest : Word}

variable {arr : ColumnArray (UpperChain (discretize T G))}
variable {a₀ : Updated T (discretize T G) G l} {b₀ : Updated T (discretize T G) G m}

theorem right_rank {L} (a : ColumnArray L) (valid : a.Valid x) :
    (a.right x).index x=(a.right x).keys.first := by
  refine le_antisymm (le_of_not_gt fun bad => ?_) ((a.right x).index_bounds x).1
  have lt := bad.trans_le ((a.right x).index_bounds x).2
  have b : (a.right x).keys.past≤L.length := by simpa [(a.right x).keys_eq] using (a.right x).keys.bounded
  have k := ((a.right x).before_after (a.valid_right valid valid le_rfl) _ (lt.trans_le b)).mpr bad
  have no : a.index x<a.index x := (a.before_after valid _ _).mp k
  exact lt_irrefl _ no

theorem split_scan (L : List Point) (order : L.Pairwise fun p q => p.1<q.1) (low : x≤y) (high : y≤u) :
    closedColumns L x y+openColumns L y u≤openColumns L x u+2 := by
  have bound (xs : List Point) : openColumns xs x y+openColumns xs y u≤openColumns xs x u := by
    induction xs with
    | nil => exact le_rfl
    | cons p ps ih =>
      simp only [openColumns,List.countP_cons,decide_eq_true_eq,mem_Ioo] at ih ⊢
      split_ifs <;> grind
  have := bound L
  have := closed_open_columns L order x y
  omega

def step : Routine R F := .seq 5 pair emit

theorem step_runs (cell : Historical.Cell tab l m) (ready : LoadedEnd s (addr l) a₀.current)
    (data : Descriptor s.heap (s.reg 135) prev low high (.ptr (addr m)) (arr.vertical m.point.1))
    (test : read s.heap data.id 8=some (kind b₀.current)) (link : read s.heap data.id 6=some rest)
    (left : BackedAt s.heap addr l) (right : BackedAt s.heap addr m)
    (th : Thread s.heap roof_ loc) (model : RoofSite X T (discretize T G) G l.point.1 m.point.1)
    (shrink : upperClosure T⊆upperClosure V)
    (valid : ∀x∈Icc l.point.1 m.point.1,arr.Valid x) (rank : arr.index l.point.1=arr.keys.first)
    (start : AtRank roof_ loc (arr.left m.point.1).keys.first (s.reg 138) next)
    (stop : AtRank roof_ loc (arr.left m.point.1).keys.past low high) :
    ∃t,step.Runs s t (2000*(closedColumns roof_ l.point.1 m.point.1+4)+85) (s.size+3) ∧
      Grows s.heap t.heap ∧ (∀k : Reg,k.val<134 → t.reg k=s.reg k) ∧
      LoadedEnd t (addr m) b₀.current ∧ t.reg 135=rest ∧ t.reg 138=low ∧ t.reg 139=reuseBit rest ∧
      Record t.heap (t.reg 134) (s.reg 134) (s.reg 135) (arr.vertical m.point.1) a₀.current b₀.current := by
  obtain ⟨red,blue⟩ := stationed cell a₀ b₀ left right shrink
  let cut := AlignedArray.init arr (upperChain_increasing _) _ _ cell.width.le valid
  have lower : AtRank roof_ loc (cut.store.index l.point.1) (s.reg 138) next := by
    change AtRank _ _ (arr.index _) _ _
    rw [rank]
    exact start
  obtain ⟨u,part,g,regs,ready',low_,ans,hit⟩ := pair_runs ready data test th model red blue lower stop
  obtain ⟨t,last_,g',kept,done_,next_,at_,flag_,out⟩ := emit_runs ready'
    ((regs _ (by decide)).trans data.port) (g.read link) (g.sample data.sample) ans hit
  have run := Routine.seq_runs 5 part last_
  have peak := part.output_size
  rw [regs _ (by decide),regs _ (by decide)] at out
  exact ⟨t,run.mono (by omega) (by omega),g.trans g',
    fun k lt => (kept _ lt).trans (regs _ (by omega)),done_,next_,at_.trans low_,flag_,out⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
