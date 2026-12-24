module

public import DCH.Merger.Machine.ScanPivotNativeDispatch
public import DCH.Merger.Machine.SoloGeometry
import Mathlib.Tactic

/-! A legal insertion retaining the old coordinate is a singleton. Detect this by reading the caller base of the packet head and comparing it with the base stored in the pivot handle. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Init

def compareHead : Small := .seq (load 0 0 7)
  (.seq (assign (.clear 6)) (.branch (.equal 1 6) .skip (load 1 0 6)))

theorem compareHead_exec (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (packet : Packet D s.heap L (s.reg 1))
    (legal : LegalReplace I d p L) :
    ∃u,compareHead.exec s=some u ∧ u.heap=s.heap ∧ u.reg 0=s.reg 0 ∧ u.reg 1=s.reg 1 ∧
      u.reg 9=s.reg 9 ∧ (Comparison.equal 6 7).target u=some (decide (p∈L)) := by
  obtain ⟨first,base,lk,px,py⟩ := initial.1.point legal.exposed
  let b := s.put 7 (.ptr (D.base p))
  let z := b.put 6 .nil
  have go : (load 0 0 7).exec s=some b := load_exec arg first
  have clear : (assign (.clear 6)).exec b=some z := rfl
  obtain ⟨ys,front,chain,pts,bases⟩ := packet.contents
  cases ys with
  | nil =>
    refine ⟨z,?_,rfl,rfl,rfl,rfl,?_⟩
    · have nil_ : z.reg 6=.nil := by simp [z,Store.put]
      have front' : z.reg 1=.nil := front
      simp [compareHead,Script.exec,go,clear,Comparison.target,front',nil_]
    · simp [z,b,Store.put,Comparison.target,←pts]
  | cons y ys =>
    obtain ⟨row,address,field,_,⟨base',lk',yx,yy⟩,_⟩ := chain
    have same : y.base=D.base p ↔ p∈L := by
      constructor
      · intro eq
        rw [eq,lk] at lk'
        obtain rfl := Option.some.inj lk'
        have pt : p=y.point := Prod.ext (Word.scalar.inj (px.symm.trans yx)) (Word.scalar.inj (py.symm.trans yy))
        rw [←pts,pt];exact List.mem_cons_self
      · intro keep
        have one := Solo.retain_one initial.1.index.choose_spec.legal legal keep
        have he := (List.cons.inj (pts.trans one)).1
        exact (bases y List.mem_cons_self).trans (congrArg D.base he)
    have front' : z.reg 1=.ptr y.addr := front
    have step : (load 1 0 6).exec z=some (z.put 6 (.ptr y.base)) :=
      load_exec front' (by change FingerTree.Code.read s.heap _ _=_;simp [FingerTree.Code.read,address,field])
    refine ⟨z.put 6 (.ptr y.base),?_,rfl,rfl,rfl,rfl,?_⟩
    · have nil_ : z.reg 6=.nil := by simp [z,Store.put]
      simp [compareHead,Script.exec,go,clear,Comparison.target,front',nil_,step]
    · simp [Comparison.target,Store.put,z,b,same]

theorem unchanged (initial : Stored D dir l r A B I start s.heap)
    (legal : LegalReplace I d p L) (keep : p∈L) :
    Result D s (s.put 0 .nil) dir l r A B es I d p L start start := by
  have one := Solo.retain_one initial.1.index.choose_spec.legal legal keep
  have id_ (xs : List Point) : splice p [p] xs=xs := by
    induction xs with
    | nil => rfl
    | cons z zs ih => by_cases m : z=p <;> simp [splice,m,ih]
  have eq : target_=I := by cases d <;> simp [Inputs.replace,one,id_,Inputs.write,Inputs.side]
  have report : fresh_=[] := by
    rw [eq]
    exact List.filter_eq_nil_iff.mpr fun q hq => by simp [hq]
  refine ⟨?_,fun _ _ => rfl,?_,?_,⟨A,B,?_,?_,?_⟩,fun _ _ _ => rfl⟩
  · rw [report,one];simp [Store.size,Store.put]
  · rw [eq];exact initial.1.valid
  · simp [report]
  · rw [eq];exact initial
  · rw [report,eq]
    exact ⟨s.heap,[],initial,Extends.refl _,rfl,trivial,rfl,by simp,by simp⟩
  · rw [eq]
    exact ⟨fun _ h _ => h,fun q h _ => ⟨q,h,rfl⟩⟩

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
