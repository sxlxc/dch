module

public import DCH.Unified.Merger.GuardWindowBridge.Wire
public import DCH.Unified.Merger.GuardWindowBridge.Hull
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Finish
open PhysMergerWindow
open Arena (back front Thread)

def cleanup := Routine.seq 8 (freeSpine 4 2 3 8) spliceHullArcRoutine
def program : Routine (16+Wire.Width) 10 :=
  .seq (Fin.castAdd Wire.Width 8) (RegisterMap.program Wire.program (Banks.right 16 Wire.Width))
    (cleanup.bank Wire.Width)

structure Anchors (d : Directory) (I J : Inputs) (p : Point) (old : LocatorTable)
    (r : Fin 16 → Word) (h : Rows 10) (ids : List ℕ) where
  loc : LocatorTable
  pre : List Point
  post : List Point
  l : Word
  u : Word
  roof : Rows 10
  live : Rows 10
  heap : h = roof ∪ live
  sep : roof.Disjoint live
  keys : roof.keys = ids.toFinset
  unique : ids.Nodup
  path : Spine 4 roof (r 2) ids
  cut : I.visible = pre ++ p :: post
  route : Arc.Routes d J loc live
  inj : Set.InjOn d.base (↑J.points : Set Point)
  stable : ∀ x ∈ I.visible, x ∈ J.visible → loc.locate x = old.locate x
  left : Thread (Hull.links live) .nil (pre.map old.locate) l
  right : Thread (Hull.links live) u ((Hull.suffixFor J p post).map old.locate) .nil
  prev : r 10 = back (pre.map old.locate) .nil
  port : r 12 = front ((Hull.suffixFor J p post).map old.locate) .nil
  last : Hull.suffixFor J p post = [] → r 0 = back (J.visible.map loc.locate) .nil

structure Result (d : Directory) (I J : Inputs) (old : LocatorTable)
    (t : Store (16+Wire.Width) 10) (next : LocatorTable) (ads : List ℕ) : Prop where
  packet : ReportPacket10 d t.heap next (t.reg 0) (I.report J) ads
  valid : next.Valid J
  stable : ∀ x ∈ I.visible, x ∈ J.visible → next.locate x = old.locate x
  hull : ∃ g out, t.heap = g ∪ out ∧ g.Disjoint out ∧ out.keys = ads.toFinset ∧
    ads.Nodup ∧ ads.length = (I.report J).length ∧ Update.Shells d g next J ∧
    DirectLinks.DLL g 8 9 .nil (J.visible.map next.locate)

variable {d : Directory} {I : Inputs} {side : Bool} {p : Point} {L : List Point}
    {old : LocatorTable} {r : Fin 16 → Word} {ids : List ℕ}
local notation "J" => I.replace side p L

def cost (m n : ℕ) := 1+(7*m+4+(63*n+46))

theorem run {s v : Store Wire.Width 10} {time peak : ℕ}
    (go : Wire.program.Runs s v time peak)
    (a : Anchors d I J p old r v.heap ids) (edit : LegalReplace I side p L) :
    ∃ t next ads, program.Runs (Banks.store r s.reg s.heap) t
        (time + cost ids.length (I.report J).length) (peak+2*(I.report J).length) ∧
      Result d I J old t next ads ∧
      t.heap.keys = (v.heap.keys \ ids.toFinset) ∪ ads.toFinset ∧
      t.heap.keys.card+ids.length = v.heap.keys.card+ads.length ∧
      ∀ i, t.reg (Banks.right 16 Wire.Width i) = v.reg i := by
  obtain ⟨u,free,eq,_,_,keep⟩ := freeSpine_runs (s:=⟨r,v.heap⟩) 4 2 3 8
    (by decide) (by decide) (by decide) a.heap a.sep a.keys a.unique a.path
  obtain ⟨w,g,out,ads,next,pub,h,sep,keys,k,nd,len,packet,valid,stable,sh,dll,_⟩ :=
    spliceHullArcRoutine_runs (s:=u) edit a.cut (by rw [eq];exact a.route) a.inj a.stable
      (by rw [eq];exact a.left) (by rw [eq];exact a.right)
      ((keep 10 (by decide) (by decide) (by decide)).trans a.prev)
      ((keep 12 (by decide) (by decide) (by decide)).trans a.port)
      (fun e => (keep 0 (by decide) (by decide) (by decide)).trans (a.last e))
  have tail := Routine.seq_runs 8 free pub
  have seq := Routine.seq_runs (Fin.castAdd Wire.Width (8 : Fin 16))
    (Banks.right_runs (a:=r) go) (cleanup.bank_runs v.reg tail)
  have le : v.heap.keys.card ≤ peak := go.output_size
  have mid : u.size ≤ v.heap.keys.card := free.output_size
  refine ⟨_,next,ads,seq.mono (by unfold cost;omega) ?_,
    ⟨packet,valid,stable,g,out,h,sep,k,nd,len,sh,dll⟩,?_,?_,fun _ => Banks.right_reg ..⟩
  · change max peak (max v.heap.keys.card _) ≤ _;omega
  swap
  · change w.heap.keys.card + ids.length = _
    rw [h,rows_union_card sep,keys,eq,k,List.toFinset_card_of_nodup nd,
      congrArg Finmap.keys a.heap,rows_union_card a.sep,a.keys,List.toFinset_card_of_nodup a.unique]
    omega
  change w.heap.keys = _
  rw [h,Finmap.keys_union,k,keys,eq,congrArg Finmap.keys a.heap,Finmap.keys_union,← a.keys]
  congr 1
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_union,Finmap.mem_keys]
  by_cases m : i ∈ a.roof
  · simp [m,a.sep i m]
  simp [m]

end Finish

end DCH.Unified.Merger.GuardWindowBridge
