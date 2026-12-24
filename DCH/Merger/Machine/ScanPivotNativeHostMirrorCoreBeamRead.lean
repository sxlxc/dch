module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamTips
import Mathlib.Tactic

/-! A direct four-field read supplies both color operands and the current clipping descriptor. Resolve the preceding guard in constant time even for the leftmost descriptor. -/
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

def LeftAt (h : Storage) (root prev : Word) (i : ℕ) :=
  (prev=.nil ∧ root=.ptr i) ∨ ∃j,prev=.ptr j ∧ read h j 2=some (.ptr i)

def leftGuard : Code := .branch (.equal 136 5) (assign (.copy 60 136)) (load 136 2 136)

def pairData : Code := .seq (load 134 0 148) <| .seq (load 134 1 149) <|
  .seq (load 134 2 135) <| .seq (load 135 7 136) <| .seq leftGuard (load 135 2 135)

theorem left_guard {root : Word} (left : LeftAt s.heap root prev i)
    (before : s.reg 136=prev) (null : s.reg 5=.nil) (first : s.reg 60=root) :
    leftGuard.exec s=some (s.put 136 (.ptr i)) := by
  rcases left with ⟨nil_,base⟩|⟨j,ptr,link⟩
  · simp [leftGuard,Script.exec,Comparison.target,before,nil_,null,assign,Atom.exec,Assignment.eval,first,base]
  have get : (load 136 2 136 : Code).exec s=some (s.put 136 (.ptr i)) := read_exec (before.trans ptr) link
  simp only [leftGuard,Script.exec,Comparison.target,before,ptr,null,reduceCtorEq,decide_false,Option.bind_some,Bool.false_eq_true,↓reduceIte,get]

structure Guards (s t : Mem) (i j : ℕ) (red blue : Option Point) : Prop where
  heap : t.heap=s.heap
  regs : ∀k : Reg,k∉[135,136,148,149] → t.reg k=s.reg k
  left : t.reg 136=.ptr i
  right : t.reg 135=.ptr j
  red_ : exitSample t.heap (t.reg 148) red
  blue_ : exitSample t.heap (t.reg 149) blue

theorem pair_data (s : Mem) {z}
    (data : Descriptor s.heap front prev low high (.ptr j) p)
    (pair : Record s.heap (s.reg 134) tip front z left right_)
    (leftAt : LeftAt s.heap (s.reg 60) prev i) (null : s.reg 5=.nil) :
    ∃t,pairData.exec s=some t ∧ Guards s t i j (color true left) (color false right_) := by
  obtain ⟨red,blue,⟨d⟩,r,b⟩ := pair
  let u := s.put 148 red
  let v := u.put 149 blue
  let w := v.put 135 front
  let x := w.put 136 prev
  let y := x.put 136 (.ptr i)
  let t := y.put 135 (.ptr j)
  have one : (load 134 0 148 : Code).exec s=some u := read_exec d.port d.low
  have two : (load 134 1 149 : Code).exec u=some v := read_exec d.port d.high
  have three : (load 134 2 135 : Code).exec v=some w := read_exec d.port d.guard
  have four : (load 135 7 136 : Code).exec w=some x := read_exec data.port data.prev
  have five : leftGuard.exec x=some y := left_guard leftAt rfl null rfl
  have six : (load 135 2 135 : Code).exec y=some t := read_exec data.port data.guard
  refine ⟨t,?_,rfl,?_,rfl,rfl,r,b⟩
  · simp only [pairData,Script.exec,one,two,three,four,five,six,Option.bind_some]
  intro k off
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
  simp [t,y,x,w,v,u,Store.put,off]

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
