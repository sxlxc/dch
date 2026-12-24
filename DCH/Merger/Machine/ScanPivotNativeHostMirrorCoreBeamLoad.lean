module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamRead
import Mathlib.Tactic

/-! Load both physical splitter endpoint fingers, the optional red and blue ray samples, and the two guard addresses into the query registers. The old splitter base and root are preserved. -/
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

open Direct.Junction OracleArray
variable {xs ys : List ℕ} {sl : Slice (SiteInput X)} {k : Storage}

variable {oldL oldR : PointCertificate X V G}
variable {a₁ : Former oldL T (discretize T G) G} {b₁ : Former oldR T (discretize T G) G}

def fingers : Code := .seq (load 136 0 137) <| .seq (load 135 0 138) (set 142 1)
def player : Code := .seq pairData fingers

structure Preparing (s t : Mem) (i j : ℕ) (xs : List ℕ) (red blue : Option Point) : Prop where
  heap : t.heap=s.heap
  regs : ∀k : Reg,k∉[135,136,137,138,142,148,149] → t.reg k=s.reg k
  left : t.reg 136=.ptr i
  right : t.reg 135=.ptr j
  args : Driver.InputsAt t xs red blue

theorem fingers_exec {red blue} (v : Guards s t i j red blue)
    (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (left : ∃a,xs.head?=some a ∧ read s.heap i 0=some (.ptr a))
    (right : ∃b,xs.getLast?=some b ∧ read s.heap j 0=some (.ptr b)) :
    ∃u,fingers.exec t=some u ∧ Preparing s u i j xs red blue := by
  obtain ⟨a,eq,l⟩ := left
  obtain ⟨b,same,r⟩ := right
  let x := t.put 137 (.ptr a)
  let y := x.put 138 (.ptr b)
  let u := y.put 142 (.scalar 1)
  have one : (load 136 0 137 : Code).exec t=some x := read_exec v.left (v.heap ▸ l)
  have two : (load 135 0 138 : Code).exec x=some y := read_exec v.right (v.heap ▸ r)
  have three : (set 142 1 : Code).exec y=some u := rfl
  refine ⟨u,?_,v.heap,?_,v.left,v.right,⟨?_,v.red_,v.blue_,rfl⟩⟩
  · simp only [fingers,Script.exec,one,two,three,Option.bind_some]
  · intro k off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    exact (show u.reg k=t.reg k by simp [u,y,x,Store.put,off]).trans (v.regs _ (by simp [off]))
  rw [Shadow.Tips,eq,same]
  exact ⟨rfl,rfl,(v.regs _ (by decide)).trans null,(v.regs _ (by decide)).trans zero⟩

theorem Preparing.state {red blue} {f : Driver.Active}
    (prep : Preparing s t i j xs red blue) (old : Driver.At s xs f) : Driver.At t xs f := by
  refine ⟨(prep.regs _ (by decide)).trans old.base,old.mem,?_⟩
  rw [prep.heap,prep.regs _ (by decide)]
  exact old.root

theorem player_runs (s : Mem) {z}
    (data : Descriptor s.heap front prev low high (.ptr j) p)
    (pair : Record s.heap (s.reg 134) tip front z a₁.endpoint b₁.endpoint)
    (leftAt : LeftAt s.heap (s.reg 60) prev i) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (mem : Direct.Junction.Memory s.heap loc tab xs)
    (left : Anchored s.heap i xs oldL) (right : Anchored s.heap j xs oldR)
    (rows : SliceRows oldL.origin oldR.origin sl)
    (ord : oldL.origin.1≤oldR.origin.1) (fr : sl.data=tab.data) :
    ∃t,(player.code 5).Runs s t 24 s.size ∧ Preparing s t i j (segmentOf xs sl) a₁.red b₁.blue ∧
      Direct.Junction.Window t.heap loc sl (segmentOf xs sl) := by
  obtain ⟨u,ex,g⟩ := pair_data s data pair leftAt null
  obtain ⟨l,r⟩ := tips mem left right rows ord fr
  obtain ⟨t,finish,prep⟩ := fingers_exec g null zero l r
  have run : player.exec s=some t := by simp only [player,Script.exec,ex,finish,Option.bind_some]
  have red : color true a₁.endpoint=a₁.red := by cases a₁ <;> rfl
  have blue : color false b₁.endpoint=b₁.blue := by cases b₁ <;> rfl
  rw [red,blue] at prep
  exact ⟨t,(player.sound 5 run).1.mono (by decide) le_rfl,prep,prep.heap ▸ mem.slice fr⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
