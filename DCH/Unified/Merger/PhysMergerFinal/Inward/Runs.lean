module
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Terminal
import Mathlib.Tactic

/-! Inward search from an inverted station. The work only counts vertices
strictly before the first contact, or the opposite endpoint on exhaustion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

open Set
variable {S T : Finset Point} {xs ys : List Loc} {x y z : ℝ} {g : Gate}
  {loc out : Point → Loc} {a b c d : Point}
variable {H : Finset Shortcut}

structure Outcome (f : Heap) (east : Bool) (τ : Params) (xs ys : List Loc)
    (S T : Finset Point) (H : Finset Shortcut) (x y z : ℝ) (t : State) : Prop where
  range : axis east z ∈ Ioc (axis east x) (axis east y)
  above : Before east S T x z
  result : (bankRegs t 6 = .nil ∧ z = y ∧ Throughout east S T x y) ∨
    ∃ e : EdgeEquality S T H, ∃ q, e.point.1 = z ∧ Contact.Result f east τ xs ys T e t q

theorem Lanes.exec (m : Lanes f east τ xs ys S T loc out)
    (left : Starts east S x a b) (right : Starts east T x c d)
    (span : InnerSpan (UpperChain S) y) (span' : InnerSpan (UpperChain T) y)
    (range : axis east z ∈ Ioc (axis east x) (axis east y)) (above : Before east S T x z)
    (fence : Fenced (gate s) east S T loc out y)
    (cur : At s ⟨loc a,loc b,out c,out d⟩) (inc : CertRefine.Seed.Contains f s.heap)
    {P : State → Prop}
    (finish : ∀ l r u v, Ends east S z l r → Ends east T z u v →
      ∃ ans, Path f east (gate s) ⟨loc l,loc r,out u,out v⟩ ans 1 ∧ ∀ t, Output t ans → P t) :
    ∃ t, (scan east).Runs s t (charge east * count east S T x z) s.size ∧
      t.heap = s.heap ∧ Keeps s t ∧ P t := by
  obtain ⟨n,ans,le,path,ok⟩ := m.travel left right (span_at left span range.1 range.2)
    (span_at right span' range.1 range.2) range.1 above (fence.covers m range.2) finish
  obtain ⟨t,run,hp,out,keep⟩ := path.runs cur rfl inc
  exact ⟨t,run.1.mono (Nat.mul_le_mul_left _ le) le_rfl,hp,keep,ok _ out⟩

theorem Input.runs (a : Input f east τ xs ys S T x y s)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)) :
    ∃ t z, (scan east).Runs s t (charge east * count east S T x z) s.size ∧
      t.heap = s.heap ∧ Keeps s t ∧ Outcome f east τ xs ys S T H x y z t := by
  obtain ⟨loc,out,i,j,l,r,u,v,left,right,cur,last⟩ := a.lanes
  have m : Lanes f east τ xs ys S T loc out := ⟨a.signs,a.top,a.bottom,a.opp,i,j⟩
  have fence : Fenced (gate s) east S T loc out y := last
  by_cases all : Throughout east S T x y
  · have yn := all _ ⟨a.width.le,le_rfl⟩
    rw [reflected_roof,reflected_roof] at yn
    have stop : (gate s).flag = .nil := a.stop.mpr yn
    have before : Before east S T x y := fun z h => all z ⟨h.1.le,h.2.le⟩
    have range : axis east y ∈ Ioc (axis east x) (axis east y) := ⟨a.width,le_rfl⟩
    obtain ⟨t,go,hp,keep,nil⟩ := m.exec (P:=fun t => bankRegs t 6 = .nil)
      left right a.inner a.outer range before fence cur a.inc
      (fun _ _ _ _ ab cd => ⟨none,.empty (fence.stop stop ab cd),fun _ h => h⟩)
    exact ⟨t,y,go,hp,keep,range,before,.inl ⟨nil,rfl,all⟩⟩
  obtain ⟨e,range,height,above⟩ := first_contact m cuts left right a.inner a.outer a.inverted all
  obtain ⟨t,go,hp,keep,q,hit⟩ := m.exec (P:=fun t => ∃ q, Contact.Result f east τ xs ys T e t q)
    left right a.inner a.outer range above fence cur a.inc
    (fun _ _ _ _ ab cd => m.hit fence a.stop range height above ab cd)
  exact ⟨t,_,go,hp,keep,range,above,.inr ⟨e,q,rfl,hit⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
