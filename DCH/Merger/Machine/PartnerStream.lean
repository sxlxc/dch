module

public import DCH.Merger.Machine.ShellIncidence
import Mathlib.Tactic

/-! The native incidence program consumes the visible threads produced by
public creation and writes actual union-shell addresses into each event. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.ShellIncidence
open Set Overlay EventLinks PointerMachine FingerTree.Code FingerTree.Code.Flow
open scoped Classical

theorem native_vertices (rev : Bool) (loc : Point → ℕ) (xs : List Cell) (m : Memory)
    (chain : Chain m.heap (field rev) xs) (ids : ∀ q ∈ xs, loc q.point=q.addr) :
    Vertices rev m.heap (xs.map (fun q => (loc q.point,coord rev q.point.1))) := by
  have heads (ys : List Cell) (ad : ∀ q ∈ ys, loc q.point=q.addr) :
      Incidence.head (ys.map (fun q => (loc q.point,coord rev q.point.1)))=head ys := by
    cases ys with
    | nil => rfl
    | cons q qs => simp [Incidence.head,head,ad _ List.mem_cons_self]
  induction xs with
  | nil => trivial
  | cons q xs ih =>
    obtain ⟨row,lookup,base,nxt,⟨r,rd,px,_⟩,tail⟩ := chain
    have ad := ids q List.mem_cons_self
    have atTail (p : Cell) (m : p ∈ xs) := ids p (.tail _ m)
    refine ⟨⟨q.base,q.point.1,?_,?_,rfl⟩,?_,ih tail atTail⟩
    · change FingerTree.Code.read m.heap (loc q.point) 0=some _
      rw [ad]
      simp [FingerTree.Code.read,lookup,base]
    · simp [FingerTree.Code.read,rd,px]
    · change FingerTree.Code.read m.heap (loc q.point) (field rev)=_
      rw [ad,heads xs atTail]
      simp [FingerTree.Code.read,lookup,nxt]

theorem initialize_native {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (rev : Bool) (loc : Point → ℕ) (xs : List Cell) (m : Memory)
    (forward : Chain m.heap 5 xs) (back : Chain m.heap 7 xs.reverse) (points : xs.map Cell.point=UpperChain (S∪T))
    (ids : ∀ q ∈ xs, loc q.point=q.addr)
    (es : List (ℕ × Tagged)) (geom : es.map Prod.snd=EventLinks.direction (UpperChain S) (UpperChain T) rev)
    (distinct : (es.map Prod.fst).Nodup) :
    let events := es.map (fun z => (z.1,coord rev z.2.point.1))
    Incidence.Stream m.heap events → m.regs 0=Incidence.head events →
    m.regs 1=(if rev then head xs.reverse else head xs) → m.regs 2=.nil → m.regs 3=.nil →
    ∃ n : Memory, ∃ c : (machine (bytecode rev)).Call (At rev 0 m) (At rev 5 n),
      c.time ≤ 12*(es.length+xs.length)+1 ∧ c.space ≤ m.heap.keys.card ∧
      n.heap.keys=m.heap.keys ∧ Incidence.Frame m.heap n.heap events ∧
      ∀ (i : ℕ) z, (i,z) ∈ es → ∃ l r : Point,
        Adjacent (upperVertices (S ∪ T : Finset Point)) l r ∧ Mixed S T l r ∧ z.tag.InSpan l r z.point.1 ∧
        Incidence.Written n.heap (i,if rev then (.ptr (loc r),.ptr (loc l)) else (.ptr (loc l),.ptr (loc r))) := by
  dsimp only
  intro stream cur vertex prev null
  let vs := cells loc rev (UpperChain (S∪T))
  have ready : Vertices rev m.heap vs := by
    cases rev with
    | false => simpa [vs,cells,←points,List.map_map,Function.comp_def] using native_vertices false loc xs m forward ids
    | true => simpa [vs,cells,←points,←List.map_reverse,List.map_map,Function.comp_def] using
        native_vertices true loc xs.reverse m back (fun q h => ids q (List.mem_reverse.mp h))
  have head_ (ys : List Cell) (ids : ∀ q ∈ ys, loc q.point=q.addr) :
      Incidence.head ((ys.map Cell.point).map (fun p => (loc p,coord rev p.1)))=head ys := by
    cases ys with
    | nil => rfl
    | cons q qs => simp [Incidence.head,head,ids _ List.mem_cons_self]
  have vp : m.regs 1=Incidence.head vs := by
    rw [vertex]
    cases rev with
    | false => simpa [vs,cells,←points] using (head_ xs ids).symm
    | true => simpa [vs,cells,←points,←List.map_reverse] using (head_ xs.reverse (fun q h => ids q (List.mem_reverse.mp h))).symm
  obtain ⟨emitted,ord⟩ := direction_spec gp dis rev
  rw [←geom,List.pairwise_map] at ord
  obtain ⟨n,c,t,s,keys,frame,write⟩ := initialize_links _ vs m
    (by simpa [List.map_map,Function.comp_def] using distinct) stream ready cur vp prev null (List.pairwise_map.mpr ord)
  refine ⟨n,c,?_,s,keys,frame,?_⟩
  · cases rev <;> simpa [vs,cells,←points] using t
  · intro i z hz
    obtain ⟨g,d⟩ := (emitted z).mp (geom ▸ List.mem_map_of_mem (f:=Prod.snd) hz)
    obtain ⟨l,r,adj,mixed,span,br⟩ := Tagged.bridge_addresses gp dis g loc
    rw [d] at br
    have placed := write _ (List.mem_map_of_mem (f:=fun t : ℕ × Tagged => (t.1,coord rev t.2.point.1)) hz)
    exact ⟨l,r,adj,mixed,span,by simpa [vs,br] using placed⟩

end DCH.Merger.Physical.ShellIncidence
