module

public import DCH.Merger.PublishArc
public import DCH.Merger.InitialShortcuts
import Mathlib.Tactic

/-! A linear initialization of the union's incoming bridge table. Two
monotone source scans record membership on both original chains, including
an input shared by the chains and unequal points at a common abscissa. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

def memberships : List Point → List Point → List Bool × ℕ
  | [],_ => ([],0)
  | v::vs,[] =>
    let rest := memberships vs []
    (false::rest.1,rest.2+1)
  | v::vs,p::ps =>
    if p.1 < v.1 then
      let rest := memberships (v::vs) ps
      (rest.1,rest.2+1)
    else if v.1 < p.1 then
      let rest := memberships vs (p::ps)
      (false::rest.1,rest.2+1)
    else
      let rest := memberships vs ps
      (decide (p.2 = v.2)::rest.1,rest.2+1)
termination_by vs ps => vs.length+ps.length
decreasing_by all_goals simp; all_goals omega

theorem memberships_correct (V A : List Point) (sv : V.Pairwise (fun u v => u.1 < v.1))
    (sa : A.Pairwise (fun u v => u.1 < v.1)) :
    (memberships V A).1 = V.map (fun p => decide (p ∈ A)) ∧ (memberships V A).2 ≤ V.length+A.length := by
  match V,A with
  | [],_ => simp [memberships]
  | v::vs,[] =>
    obtain ⟨out,len⟩ := memberships_correct vs [] (List.pairwise_cons.mp sv).2 .nil
    simp [memberships,out]; omega
  | v::vs,p::ps =>
    obtain ⟨firstV,tailV⟩ := List.pairwise_cons.mp sv
    obtain ⟨firstA,tailA⟩ := List.pairwise_cons.mp sa
    by_cases advance : p.1 < v.1
    · obtain ⟨out,len⟩ := memberships_correct (v::vs) ps sv tailA
      have ne (q : Point) (hq : q ∈ v::vs) : q ≠ p := by
        rcases List.mem_cons.mp hq with rfl|mem
        · exact fun eq => advance.ne (congrArg Prod.fst eq.symm)
        · exact fun eq => (advance.trans (firstV _ mem)).ne (congrArg Prod.fst eq.symm)
      have restore : (v::vs).map (fun q => decide (q ∈ ps)) = (v::vs).map (fun q => decide (q ∈ p::ps)) :=
        List.map_congr_left fun q hq => by simp [ne q hq]
      rw [memberships,ite_eq_left advance,out,restore]
      simp only [List.length_cons] at len ⊢
      exact ⟨trivial,by omega⟩
    · by_cases early : v.1 < p.1
      · obtain ⟨out,len⟩ := memberships_correct vs (p::ps) tailV sa
        have no : v ∉ p::ps := by
          intro mem
          rcases List.mem_cons.mp mem with eq|there
          · exact early.ne (congrArg Prod.fst eq)
          · exact early.asymm (firstA _ there)
        simp only [List.length_cons] at len
        simp only [memberships,ite_eq_right advance,ite_eq_left early,out,List.map_cons,decide_eq_false no,List.length_cons]
        exact ⟨trivial,by omega⟩
      · obtain ⟨out,len⟩ := memberships_correct vs ps tailV tailA
        have same : p.1 = v.1 := le_antisymm (le_of_not_gt early) (le_of_not_gt advance)
        have result : v ∈ p::ps ↔ p.2 = v.2 := by
          constructor
          · intro mem
            rcases List.mem_cons.mp mem with rfl | there
            · rfl
            · exact (same.not_lt (firstA _ there)).elim
          · intro eq
            exact Prod.ext same eq ▸ List.mem_cons_self
        have restore : vs.map (fun q => decide (q ∈ ps)) = vs.map (fun q => decide (q ∈ p::ps)) := by
          apply List.map_congr_left
          intro q hq
          have diff : q ≠ p := fun eq => (firstV _ hq).ne (same.symm.trans (congrArg Prod.fst eq.symm))
          simp [diff]
        simp only [memberships,ite_eq_right advance,ite_eq_right early,List.map_cons,out,restore,result]
        simp only [List.length_cons] at len ⊢
        exact ⟨trivial,by omega⟩
termination_by V.length+A.length
decreasing_by all_goals simp; all_goals omega

structure SourceTag where
  point : Point
  left : Bool
  right : Bool
deriving DecidableEq

def tag (xs : List Point) (la lb : List Bool) := List.zipWith (fun p b => SourceTag.mk p b.1 b.2) xs (la.zip lb)

def annotate (xs A B : List Point) : List SourceTag × ℕ :=
  let a := memberships xs A
  let b := memberships xs B
  (tag xs a.1 b.1,a.2+b.2+2*xs.length)

def SourceTag.ofPoint (I : Inputs) (p : Point) : SourceTag := ⟨p,decide (p∈I.left),decide (p∈I.right)⟩

private theorem tag_maps (xs : List Point) (f g : Point → Bool) :
    tag xs (xs.map f) (xs.map g) = xs.map (fun p => ⟨p,f p,g p⟩) := by induction xs <;> simp_all [tag]

theorem annotate_correct (I : Inputs) (legal : I.Legal) :
    (annotate I.visible I.left I.right).1 = I.visible.map (SourceTag.ofPoint I) ∧
      (annotate I.visible I.left I.right).2 ≤ 4*I.visible.length+I.left.length+I.right.length := by
  have l := memberships_correct I.visible I.left (upperChain_increasing _) (legal.1 ▸ upperChain_increasing _)
  have r := memberships_correct I.visible I.right (upperChain_increasing _) (legal.2 ▸ upperChain_increasing _)
  simp only [annotate,l.1,r.1,tag_maps]
  exact ⟨rfl,by omega⟩

/-- Shared coordinates are represented by their left source when available.
Both membership bits of the preceding union vertex are kept. -/
def incoming (p : Option SourceTag) (q : SourceTag) : Option Point :=
  p.bind (fun a => if (if q.left then a.left else a.right) then none else some a.point)

def bridgesFrom (p : Option SourceTag) : List SourceTag → List (Point × Point)
  | [] => []
  | q::qs => ((incoming p q).map (fun a => (a,q.point))).toList ++ bridgesFrom (some q) qs

def chooseSide (I : Inputs) (p : Point) := !decide (p ∈ I.left)

theorem incoming_tag (I : Inputs) (q : Point) (p : Option Point) (a : Point) :
    incoming (p.map (SourceTag.ofPoint I)) (SourceTag.ofPoint I q) = some a ↔
      p = some a ∧ a ∉ I.side (chooseSide I q) := by
  cases p with
  | none => simp [incoming]
  | some b =>
    by_cases l : q ∈ I.left <;> by_cases left : b ∈ I.left <;> by_cases right : b ∈ I.right <;>
      simp [incoming,SourceTag.ofPoint,Inputs.side,chooseSide,l,left,right] <;> grind

theorem bridgesFrom_pairs (I : Inputs) (pre : List Point) (prev : Option Point) {a b : Point} :
    (a,b) ∈ bridgesFrom (prev.map (SourceTag.ofPoint I)) (pre.map (SourceTag.ofPoint I)) ↔
      ∃ l r, pre = l++b::r ∧ (l.getLast?.or prev) = some a ∧ a ∉ I.side (chooseSide I b) := by
  induction pre generalizing prev with
  | nil => simp [bridgesFrom]
  | cons p ps ih =>
    simp only [List.map_cons,bridgesFrom,List.mem_append,Option.mem_toList,Option.map_eq_some_iff,
      Prod.mk.injEq,SourceTag.ofPoint]
    have rest := ih (some p)
    change (_ ∨ (a,b) ∈ bridgesFrom ((some p).map (SourceTag.ofPoint I)) (List.map (SourceTag.ofPoint I) ps)) ↔ _
    rw [rest]
    constructor
    · rintro (⟨x,hx,rfl,rfl⟩ | ⟨l,r,eq,link,absent⟩)
      · exact ⟨[],ps,rfl,by simpa using ((incoming_tag I p prev x).mp hx).1,((incoming_tag I p prev x).mp hx).2⟩
      · refine ⟨p::l,r,congrArg (p::·) eq,?_,absent⟩
        cases l with
        | nil => simpa using link
        | cons x xs => simpa [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (l:=x::xs) (by simp)] using link
    · rintro ⟨l,r,eq,link,absent⟩
      cases l with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact .inl ⟨a,(incoming_tag I _ prev a).mpr ⟨by simpa using link,absent⟩,rfl,rfl⟩
      | cons x xs =>
        obtain ⟨rfl,eq'⟩ := List.cons.inj eq
        refine .inr ⟨xs,r,eq',?_,absent⟩
        cases xs with
        | nil => simpa using link
        | cons z zs => simpa [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (l:=z::zs) (by simp)] using link

/-- Scan the canonical union and record precisely its incoming mixed edges. -/
def initialBridges (A B : List Point) : List (Point × Point) × ℕ :=
  let V := staticUnion A B
  let marks := annotate V.1 A B
  (bridgesFrom none marks.1,V.2+marks.2+marks.1.length)

theorem initialBridges_correct (I : Inputs) (legal : I.Legal) (a b : Point) :
    (a,b) ∈ (initialBridges I.left I.right).1 ↔
      Adjacent (upperVertices I.points) a b ∧ a ∉ I.side (chooseSide I b) := by
  have eq : (staticUnion I.left I.right).1 = I.visible :=
    staticUnion_correct _ _ (legal.1 ▸ (upperChain_increasing _).imp (fun lt => lt.le)) (legal.2 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
  simp only [initialBridges,eq,(annotate_correct I legal).1]
  change (a,b) ∈ bridgesFrom ((none : Option Point).map (SourceTag.ofPoint I)) _ ↔ _
  rw [bridgesFrom_pairs]
  simp only [Option.or_none]
  constructor
  · rintro ⟨pre,r,cut,prev,absent⟩
    have adj := Publish.previous_of_cut cut
    rw [prev] at adj
    exact ⟨adj,absent⟩
  · rintro ⟨adj,absent⟩
    obtain ⟨pre,r,cut⟩ := List.append_of_mem (l:=I.visible) (mem_upperChain.mpr adj.2.1)
    exact ⟨pre,r,cut,Publish.previous_unique (b:=some a) upperVertex_x_injective
      (Publish.previous_of_cut cut) adj,absent⟩

theorem initialBridges_linear (I : Inputs) (legal : I.Legal) :
    (initialBridges I.left I.right).2 ≤ 16*(I.left.length+I.right.length) := by
  have eq : (staticUnion I.left I.right).1 = I.visible :=
    staticUnion_correct _ _ (legal.1 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
      (legal.2 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
  have h := staticUnion_linear I.left I.right
  rw [eq] at h
  obtain ⟨tags,work⟩ := annotate_correct I legal
  simp only [initialBridges,eq,tags,List.length_map]
  omega

end DCH.Merger
