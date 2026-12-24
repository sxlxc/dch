module

public import DCH.Hull.ChartBucketSplitCapture
import Mathlib.Tactic

/-! Read the actual output registers of a full-page repair. The first
49 registers remain available to propagate the two descriptors to the
parent. The final bank stores the newly extended log. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Event
open BucketMemory.Native.Historical (SideAt Preserves)
open Merger.Physical.BridgeCode (Script Atom ops)
open NavigationPublishSplit (available)
open NavigationChildren (Cell Spine)
open scoped Classical

variable {h k d : Rows 6} {fb : Row} {tag : Point→ℕ} {page : ℕ→ℕ}
variable {w parent : Word} {xs : List Event}

theorem Raw.project (old : Raw page tag h fb w parent xs)
    (keep : PageEditMachine.Kept (Arena.project h) (Arena.project k)) :
    Raw page tag k fb w parent xs := by
  induction xs generalizing w parent with
  | nil => exact old
  | cons ev xs ih =>
    obtain ⟨i,v,a,ptr,rd,left,right,root,edge,cut,tail⟩ := old
    obtain ⟨z,hit,eq⟩ := LeafPage.Numeric.physical (keep _ _ (LeafPage.data rd))
    have same (j : Fin 4) : z (Fin.castAdd 2 j)=v (Fin.castAdd 2 j) := congrFun eq j
    refine ⟨i,z,a,ptr,hit,(same 0).trans left,(same 1).trans right,root,(same 3).trans edge,
      ⟨cut.1.mono keep,cut.2⟩,ih ?_⟩
    have one : z 0=v 0 := same 0
    have two : z 2=v 2 := same 2
    rw [one,two];exact tail

theorem spine {cs : List Cell} (old : Spine h cs) (keep : Preserves h k) : Spine k cs := by
  refine ⟨old.unique,old.chain.move ?_⟩
  intro z hz
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (old.chain.live hz)
  exact (keep _ _ rd).trans rd.symm

theorem split_mono {α : Type} {child slot : α→ℕ} {r f a u e b v n ol nl or_ nr sl sr cs degree}
    (old : NavigationOverflow.Split child slot fb tag h r f a u e b v n ol nl or_ nr sl sr cs degree)
    (keep : Preserves h k) :
    NavigationOverflow.Split child slot fb tag k r f a u e b v n ol nl or_ nr sl sr cs degree :=
  ⟨old.distinct,old.left.mono keep,old.right.mono keep,spine old.leftChildren keep,spine old.rightChildren keep⟩

abbrev Mem := PointerMachine.Store (49+14) 6
abbrev Code := Script (49+14) 6
def pin (i : Fin 49) := Fin.castAdd 14 i
def high (i : Fin 14) := Fin.natAdd 49 i

def load : Code := ops [.assignment (.copy (pin 47) (high 0)),.assignment (.copy (pin 45) (high 1)),
  .assignment (.copy (high 8) (high 3))]
def loadedPages (s : Mem) :=
  ((s.put (high 0) (s.reg (pin 47))).put (high 1) (s.reg (pin 45))).put (high 3) (s.reg (high 8))
def commit := Routine.seq (high 13) (load.code (high 13)) (RegisterMap.program capture (Fin.natAddEmb 49))

structure Appended (page : ℕ→ℕ) (tag : Point→ℕ) (fb : Row) (ev : Event) (xs : List Event)
    (s t : Mem) : Prop where
  same : ∀i,t.reg (pin i)=s.reg (pin i)
  previous : Preserves s.heap t.heap
  log : Raw page tag t.heap fb (t.reg (high 8)) (.ptr (page ev.parent)) (ev::xs)
  size : t.size=s.size+2

theorem commit_runs (s : Mem) (ev : Event)
    (left : Path s.heap fb tag (page ev.old) 3 (Key.named tag ev.leftHigh))
    (right : Path s.heap fb tag (page ev.sibling) 2 (Key.named tag ev.rightLow))
    (l : s.reg (pin 47)=.ptr (page ev.old)) (r : s.reg (pin 45)=.ptr (page ev.sibling))
    (tail : Raw page tag s.heap fb (s.reg (high 8)) (s.reg (pin 47)) xs) :
    ∃t,commit.Runs s t 47 (s.size+2) ∧ Appended page tag fb ev xs s t := by
  let p := loadedPages s
  have exec : load.exec s=some p := by
    simp [p,loadedPages,load,Script.exec,ops,Atom.exec,Assignment.eval,Store.put,pin,high]
  let k := Fin.natAddEmb (m:=14) 49
  let a := RegisterMap.gather k p
  have eq₀ : a.reg 0=s.reg (pin 47) := by
    change p.reg (high 0)=_
    simp [p,loadedPages,Store.put,high]
  have eq₁ : a.reg 1=s.reg (pin 45) := by
    change p.reg (high 1)=_
    simp [p,loadedPages,Store.put,high]
  have eq₃ : a.reg 3=s.reg (high 8) := rfl
  obtain ⟨v,q,b,i,run,temp,_,_,_,raw⟩ := capture_runs (page:=page) a ev
    (d:=s.heap) (fun _ _ rd => rd) left right (eq₀.trans l) (eq₁.trans r) (by rw [eq₃,eq₀];exact tail)
  let t := RegisterMap.store k p.reg v
  have call := RegisterMap.runs capture k p.reg run
  unfold a at call
  rw [RegisterMap.store_gather] at call
  have all_ := Routine.seq_runs (high 13) (load.sound (high 13) exec).1 call
  refine ⟨t,all_.mono (by decide) (max_le (Nat.le_add_right ..) le_rfl),?_,temp.physical.base,?_,?_⟩
  · intro j
    have ne (i) : k i≠pin j := by
      intro eq
      have val := congrArg Fin.val eq
      change 49+i.val=j.val at val
      omega
    have keep : t.reg (pin j)=p.reg (pin j) := RegisterMap.outside k p.reg v.reg ne
    have diff (i) : pin j≠high i := Ne.symm (ne i)
    rw [keep]
    simp [p,loadedPages,Store.put,Function.update_of_ne (diff _)]
  · have ptr : t.reg (high 8)=v.reg 8 := RegisterMap.inside k p.reg v.reg 8
    rw [ptr];exact raw.mono temp.reads
  · change v.heap.keys.card=a.heap.keys.card+2
    rw [temp.physical.keys,Finset.card_union_of_disjoint temp.physical.fresh,
      List.toFinset_card_of_nodup temp.unique]
    rfl

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
