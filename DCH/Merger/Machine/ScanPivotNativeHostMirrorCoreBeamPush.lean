module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamPair
import Mathlib.Tactic

/-! Publish a pair of ray exits with a backlink to its exact clipping descriptor and a copy of its projection. The new stack and its two optional samples cost at most three fresh rows per cell. -/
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

def packet : Code := .seq (assign (.copy 140 146)) <| .seq (assign (.copy 149 147)) <|
  .seq (assign (.copy 135 148)) <| .seq (assign (.copy 134 149)) (triple 135 159 160 161)

def push : Routine R F := .seq 5 (packet.code 5) framePush

def Record (h : Storage) (tip prior row : Word) (p : Point) (left right_ : initial_) :=
  ∃red blue,Nonempty (Descriptor h tip prior red blue row p) ∧
    exitSample h red (color true left) ∧ exitSample h blue (color false right_)

theorem Record.grows {k} (row : Record h tip prev front p left right_) (g : Grows h k) :
    Record k tip prev front p left right_ := by
  obtain ⟨red,blue,⟨d⟩,r,b⟩ := row
  exact ⟨red,blue,⟨d.grow g⟩,exit_grows g r,exit_grows g b⟩

theorem packet_exec (s : Mem) (ptr : s.reg 135=.ptr i) (sample : Sample s.heap i p) :
    ∃t,packet.exec s=some t ∧ t.heap=s.heap ∧ Nonempty (Output t p 159 160 161) ∧
      t.reg 146=s.reg 140 ∧ t.reg 147=s.reg 149 ∧ t.reg 148=s.reg 135 ∧
      t.reg 149=s.reg 134 ∧ ∀k : Reg,k.val<146 → t.reg k=s.reg k := by
  let u := (((s.put 146 (s.reg 140)).put 147 (s.reg 149)).put 148 (s.reg 135)).put 149 (s.reg 134)
  obtain ⟨a,at_,x,y,d⟩ := sample
  have data : Triple u.heap i a := ⟨x,y,d⟩
  obtain ⟨t,run,heap,tx,ty,td,k⟩ := data.exec 135 159 160 161 (s:=u) ptr
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t,?_,heap,⟨⟨a,at_,tx,ty,td⟩⟩,k _ (by decide) (by decide) (by decide),
    k _ (by decide) (by decide) (by decide),k _ (by decide) (by decide) (by decide),
    k _ (by decide) (by decide) (by decide),?_⟩
  · exact run
  intro j lt
  have ne (l : Reg) (hi : 146≤l.val) : j≠l := fun e => (lt.trans_le hi).ne (congrArg Fin.val e)
  exact (k _ (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))).trans
    (by simp [u,Store.put,ne 146 (by decide),ne 147 (by decide),ne 148 (by decide),ne 149 (by decide)])

theorem push_runs (s : Mem) (ptr : s.reg 135=.ptr i) (sample : Sample s.heap i p)
    (red : exitSample s.heap (s.reg 140) (color true left))
    (blue : exitSample s.heap (s.reg 149) (color false right_)) :
    ∃t,push.Runs s t 40 (s.size+1) ∧ ShotFrame s t ∧
      Record t.heap (t.reg 149) (s.reg 134) (s.reg 135) p left right_ := by
  obtain ⟨u,ex,h,⟨out⟩,r,b,station,stack,k⟩ := packet_exec s ptr sample
  obtain ⟨t,tail,size,g,⟨desc,_⟩,regs⟩ := push_frame u out
  have run := Routine.seq_runs 5 (packet.sound 5 ex).1 tail
  have sz : u.size=s.size := congrArg (fun h => h.keys.card) h
  have g' : Grows s.heap t.heap := h ▸ g
  rw [station,stack] at desc
  refine ⟨t,run.mono (by decide) (by omega),⟨g',?_,by omega⟩,
    _,_,⟨desc⟩,?_,?_⟩
  · intro j lt
    have ne (l : Reg) (hi : 143≤l.val) : j≠l := fun e => (lt.trans_le hi).ne (congrArg Fin.val e)
    exact (regs _ (ne _ (by decide)) (ne _ (by decide))).trans (k _ (by omega))
  · rw [r];exact exit_grows g' red
  · rw [b];exact exit_grows g' blue

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
