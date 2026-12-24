module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamStep
import Mathlib.Tactic

/-! The complete ordered descriptor walk. Each pair stores its two optional shadow samples and a backlink to the original descriptor. Intermediate growth protects all source nodes, rank fingers and previously published records. -/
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

variable {sites : Sites tab l n} {base : Finset ℕ} {bands : List (SiteBand X T G)}

inductive Refreshed (h : Storage) (loc : Point→ℕ) (node : prior_→ℕ) (tab : CandidateTable X) :
    {p q : prior_} → (s : Sites tab p q) → edited_ p → ColumnArray roof_ → List (SiteBand X T G) →
      Finset ℕ → Word → Word → Word → Word → Word → Word → Prop
  | done (p : prior_) (a : edited_ p) (arr : ColumnArray roof_) (base lo hi prev tip) :
      Refreshed h loc node tab (.done p) a arr [] base lo hi prev .nil tip tip
  | step {p q r : prior_} {cell : Historical.Cell tab p q} {tail : Sites tab q r}
      {a : edited_ p} {b : edited_ q} {arr : ColumnArray roof_}
      {base lo hi prev next low high row front back tip middle last}
      (start : AtRank roof_ loc (arr.left q.point.1).keys.first lo hi)
      (stop : AtRank roof_ loc (arr.left q.point.1).keys.past low high)
      (data : Descriptor h row prev low high (.ptr (node q)) (arr.vertical q.point.1))
      (fresh : data.id∉base)
      (test : read h data.id 8=some (kind b.current))
      (link : read h data.id 6=some next)
      (head : Historical.Step (sharpWindows X (discretize T G)) cell a b front)
      (shots : Record h middle tip row (arr.vertical q.point.1) a.current b.current)
      (rest : Refreshed h loc node tab tail b (arr.right q.point.1) back
        (insert data.id base) low high row next middle last) :
      Refreshed h loc node tab (.step cell tail) a arr (front++back) base lo hi prev row tip last

def loop : Routine R F := .repeatWhile (.less 19 139) 5 step

def cost (L : List Point) {l n : prior_} (sites : Sites tab l n) :=
  2000*openColumns L l.point.1 n.point.1+12200*sites.records.length+1

theorem loop_runs (issued : Issued h loc addr tab sites a₀ arr bands base low high prev front)
    (model : RoofSite X T (discretize T G) G l.point.1 n.point.1)
    (shrink : upperClosure T⊆upperClosure V)
    (valid : ∀x∈Icc l.point.1 n.point.1,arr.Valid x)
    (rank : arr.index l.point.1=arr.keys.first)
    (anchors : ∀p∈l::sites.records,BackedAt h addr p)
    (th : Thread h roof_ loc)
    (s : Mem) (grown : Grows h s.heap) (ready : LoadedEnd s (addr l) a₀.current)
    (cursor : s.reg 138=low) (row : s.reg 135=front) (bit : s.reg 139=reuseBit front) :
    ∃t,loop.Runs s t (cost roof_ sites) (s.size+3*sites.records.length) ∧
      Grows s.heap t.heap ∧ (∀k : Reg,k.val<134 → t.reg k=s.reg k) ∧
      Refreshed t.heap loc addr tab sites a₀ arr bands base low high prev front (s.reg 134) (t.reg 134) := by
  induction issued generalizing s with
  | done =>
    have no : (Comparison.less 19 139).target s=some false := by
      norm_num [Comparison.target,ready.zero,bit,reuseBit]
    exact ⟨s,(Routine.while_done (body:=step) (reg:=5) no).mono (by unfold cost;omega) (by omega),
      .refl _,fun _ _ => rfl,.done ..⟩
  | @step l m n cell tail a b arr base lo hi prev next low high p front back start stop desc fresh test link head rest ih =>
    have go : (Comparison.less 19 139).target s=some true := by
      norm_num [Comparison.target,ready.zero,bit,reuseBit,desc.port]
    have validL (x) (hit : x∈Icc l.point.1 m.point.1) := valid x ⟨hit.1,hit.2.trans tail.order⟩
    have at_ := validL _ ⟨cell.width.le,le_rfl⟩
    have validR (x) (hit : x∈Icc m.point.1 n.point.1) :=
      arr.valid_right at_ (valid x ⟨cell.width.le.trans hit.1,hit.2⟩) hit.1
    have nextAnchors (p) (mem : p∈m::tail.records) := anchors p (List.mem_cons_of_mem _ mem)
    have seen : Descriptor s.heap (s.reg 135) prev low high (.ptr (addr m)) (arr.vertical m.point.1) :=
      row ▸ desc.grow grown
    have id_ : seen.id=desc.id := Word.ptr.inj (seen.port.symm.trans (row.trans desc.port))
    obtain ⟨u,work,g,kept,ready',row',cursor',bit',record⟩ := step_runs cell ready seen
      (b₀:=b) (by rw [id_];exact grown.read test) (rest:=next) (by rw [id_];exact grown.read link)
      ((anchors _ List.mem_cons_self).grows grown) ((nextAnchors _ List.mem_cons_self).grows grown)
      (th.grows grown) (model.restrict le_rfl tail.order) shrink validL rank (next:=hi)
      (by rw [cursor];exact start) stop
    obtain ⟨t,last_,g',low_,done_⟩ := ih (model.restrict cell.width.le le_rfl) validR
      (right_rank arr at_) nextAnchors u (grown.trans g) ready' cursor' row' bit'
    have run := Routine.while_step go work last_
    have size := work.output_size
    have final_ := g.trans g'
    have total := grown.trans final_
    rw [row] at record
    refine ⟨t,run.mono ?_ ?_,final_,fun k lt => (low_ _ lt).trans (kept _ lt),
      .step start stop (desc.grow total) fresh (total.read test) (total.read link) head (record.grows g') done_⟩
    · have paid := split_scan roof_ (upperChain_increasing _) cell.width.le tail.order
      simp only [cost,Sites.records,List.length_cons]
      omega
    simp only [Sites.records,List.length_cons]
    omega

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
