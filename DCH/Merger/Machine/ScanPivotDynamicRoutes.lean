module

public import DCH.Merger.Machine.ScanPivotDynamicBind
public import DCH.Merger.Machine.ScanPivotDynamicWitness
import Mathlib.Tactic

/-! Carry the two books over the actual list of tagged strikes. In a demotion the second invocation takes both its manager and both books directly from the result of the first. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Symbolic
open Specialized (Setting)
open Filter
open PaperReplace.Extended (Domain)
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Setting}
  {v : Concrete s} {id k : ℕ} {ans : CallResult (Concrete s)}
  {w z : Bordered.State s.inner} {h h' : Inventory} {r : CallResult (Bordered.State s.inner)}
  {xs : List (Augment.Invocation s)} {a : Augment.Invocation s}
local notation "J" => I.replace d p L

inductive Route (s : Setting) :
    Bordered.State s.inner → Inventory → List (Augment.Invocation s) →
    Bordered.State s.inner → Inventory → ℕ → Prop
  | nil {w : Bordered.State s.inner} {h : Inventory} : Route s w h [] w h 0
  | cons {w z : Bordered.State s.inner} {h t u : Inventory} {xs} {k n}
      {a : Augment.Invocation s} {I : Inputs} {loc next : LocatorTable} {p : Point}
      (ok : Bordered.rep w I loc) (edit : LegalReplace I a.d p a.packet)
      (at_ : loc.locate p=a.id)
      (one : Recorded w I loc h a.d p a.packet a.out next t k)
      (tail : Route s a.out.state t xs z u n) :
      Route s w h (a::xs) z u (k+n)

theorem travel (own : Own w h) (path : Augment.Path tagged s w xs z) :
    ∃t n,Route s w h xs z t n ∧ Own z t := by
  induction path generalizing h with
  | nil => exact ⟨_,_,.nil,own⟩
  | @cons w z a xs run charged tail ih =>
    obtain ⟨_,_,first,_,_⟩ := charged
    obtain ⟨⟨I,loc,p,ok,old,edit,new_,eq⟩,_⟩ := first
    rw [←eq] at run
    obtain ⟨next,t,k,one⟩ := recorded s.cover ok old edit new_ own run
    obtain ⟨u,n,route,after⟩ := ih one.ready
    exact ⟨u,k+n,.cons ok edit eq one route,after⟩

theorem Route.paid (route : Route s w h xs z h' k) :
    k+energy z h'≤energy w h+2*bound*(xs.length+(xs.map (fun a => a.packet.length)).sum) := by
  induction route with
  | nil => simp
  | @cons w z h t u xs k n a I loc next p ok edit _ one _ ih =>
    have bill := strike (s:=s) ok edit one
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [show xs.length+1+(a.packet.length+(xs.map (fun x => x.packet.length)).sum)=
      (1+a.packet.length)+(xs.length+(xs.map (fun x => x.packet.length)).sum) by omega,
      Nat.mul_add]
    omega

structure Tracked (s : Setting) (v : Concrete s) (h : Inventory) (d : Bool)
    (id : ℕ) (L : List Point) (ans : CallResult (Concrete s)) (k : ℕ)
    (h' : Inventory) (work : ℕ) : Prop where
  run : (Specialized.ops s).replace v d id L ans
  bill : tagged.Added s v d id L ans k
  path : ∃xs,Linked s v d id L xs ans ∧ Augment.Path tagged s v.core.raw xs ans.state.core.raw ∧
    (xs.map Augment.Invocation.fee).sum=k ∧ Augment.TraceForm s d L xs ∧
    (xs.map (fun a => a.out.time)).sum≤ans.time ∧
    Route s v.core.raw h xs ans.state.core.raw h' work

theorem track (own : Own v.core.raw h)
    (run : (Specialized.ops s).replace v d id L ans) (added : meter.added s v d id L ans k) :
    ∃h' work, Tracked s v h d id L ans k h' work ∧ Own ans.state.core.raw h' := by
  obtain ⟨xs,same,path,total,form,clock⟩ := linked added
  obtain ⟨_,_,route,after⟩ := travel own path
  exact ⟨_,_,⟨run,added,xs,same,path,total,form,clock,route⟩,after⟩

theorem Tracked.paid {work : ℕ} (trace : Tracked s v h d id L ans k h' work) :
    work+energy ans.state.core.raw h'≤energy v.core.raw h+6*bound*(1+L.length) := by
  obtain ⟨xs,_,_,_,form,_,route⟩ := trace.path
  obtain ⟨count,packets⟩ := form.counts
  apply route.paid.trans
  rw [show 6*bound=(2*bound)*3 by omega,Nat.mul_assoc (2*bound)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction
