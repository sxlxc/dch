module

public import DCH.JoinDelete.LocatorBatch
public import DCH.JoinDelete.TombstoneFlush
import Mathlib.Tactic

/-! Transfer the stack facts from the retained public merger heap to the
freshly spliced level list. Distinct report points give disjoint stacks
because a shell decodes its unique point-bearing base. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.LocatorStack
open PointerMachine FingerTree.Code Merger.Physical SourceSplice
open scoped Classical

theorem BatchFrame.payload {h k slots xs c} (fr : BatchFrame h k slots xs) (s : HasPayload h c) : HasPayload k c := by
  obtain ⟨edge,r,lk,x,y⟩ := s
  have xx : FingerTree.Code.read h c.base 0=some (.scalar c.point.1) := by simp [FingerTree.Code.read,lk,x]
  have yy : FingerTree.Code.read h c.base 1=some (.scalar c.point.2) := by simp [FingerTree.Code.read,lk,y]
  obtain ⟨row,stored,vx⟩ := fetch ((fr.fields _ 0 (by decide) (by decide) (by decide)).trans xx)
  exact ⟨(fr.fields _ 0 (by decide) (by decide) (by decide)).trans edge,row,stored,vx,
    by simpa [FingerTree.Code.read,stored] using (fr.fields _ 1 (by decide) (by decide) (by decide)).trans yy⟩

theorem Before.region_away {h slots c q} (s : Before h slots c) (p : HasPayload h q) (other : HasPayload h c)
    (ne : q.point≠c.point) : q.addr∉region slots c := by
  intro ov
  rcases (List.mem_cons.mp ov).imp_right List.mem_cons.mp with addr|base|onStack
  · exact ne (shell_same p other addr)
  · exact base_not_shell other.2 p base.symm
  · have bases := Word.ptr.inj (Option.some.inj (p.1.symm.trans (s.stack.bases _ onStack)))
    exact ne (base_same p.2 other.2 bases)

theorem BatchFrame.thread {h k slots xs node ys} (fr : BatchFrame h k slots xs) (th : Thread h node ys) : Thread k node ys := by
  have f := th.forward.copy (fun i _ => fr.fields i 1 (by decide) (by decide) (by decide))
  refine ⟨f,th.backward.copy (fun i _ => fr.fields i 8 (by decide) (by decide) (by decide)),th.unique,
    build_chain _ f.2 fun q hq => fr.payload (SourceSplice.Chain.hasPayload th.cells hq)⟩

theorem BatchFrame.span {h k slots xs node d live stop points w} (fr : BatchFrame h k slots xs)
    (old : TombstoneFlush.Span h d live node stop points w) : TombstoneFlush.Span k d live node stop points w := by
  induction points generalizing w with
  | nil => exact old
  | cons p ps ih =>
    obtain ⟨i,next,cur,ne,base,edge,mark,⟨ys,q,th,here,pt,addr⟩,tail⟩ := old
    exact ⟨i,next,cur,ne,(fr.fields _ 0 (by decide) (by decide) (by decide)).trans base,
      (fr.fields _ 1 (by decide) (by decide) (by decide)).trans edge,(fr.fields _ 3 (by decide) (by decide) (by decide)).trans mark,
      ⟨ys,q,fr.thread th,here,pt,addr⟩,ih tail⟩

private theorem independent_of {h : Storage} (xs : List Cell) (slots : Point→List ℕ)
    (state : ∀ c∈xs,Before h slots c) (data : ∀ c∈xs,HasPayload h c) (nd : (xs.map Cell.point).Nodup) :
    Independent slots xs := by
  have classify (c) (hc : c∈xs) (i) (hi : i∈region slots c) :
      (i=c.base ∧ FingerTree.Code.read h i 0=some (.scalar c.point.1)) ∨
      FingerTree.Code.read h i 0=some (.ptr c.base) := by
    obtain h|h|h := List.mem_cons.mp hi |>.imp_right List.mem_cons.mp
    · exact .inr (h ▸ (state c hc).base)
    · obtain ⟨r,lk,x,_⟩ := (data c hc).2
      refine .inl ⟨h,?_⟩;rw [h];simp [FingerTree.Code.read,lk,x]
    · exact .inr ((state c hc).stack.bases i h)
  have distinct : xs.Pairwise (fun c q => c.point≠q.point) := List.pairwise_map.mp nd
  apply distinct.imp_of_mem
  intro c q hc hq different i ci qi
  have no (same : c.base=q.base) : False := by
    obtain ⟨r,lk,x,y⟩ := (data c hc).2
    obtain ⟨s,sk,x',y'⟩ := (data q hq).2
    rw [←same,lk] at sk
    obtain rfl := Option.some.inj sk
    exact different (Prod.ext (Word.scalar.inj (x.symm.trans x')) (Word.scalar.inj (y.symm.trans y')))
  rcases classify c hc i ci with ⟨ia,ca⟩|ca <;> rcases classify q hq i qi with ⟨ib,cb⟩|cb
  · exact no (ia.symm.trans ib)
  · cases Option.some.inj (ca.symm.trans cb)
  · cases Option.some.inj (ca.symm.trans cb)
  · exact no (Word.ptr.inj (Option.some.inj (ca.symm.trans cb)))

theorem prepare {h k : Storage} (d : Directory) (xs : List Cell) (L : List Point) (pts : xs.map Cell.point=L)
    (nd : L.Nodup) (stack : ∀ p∈L,∃ s,Stack h (d.base p) s)
    (data : ∀ c∈xs, c.base=d.base c.point ∧ HasPayload k c)
    (fresh : ∀ c∈xs,c.addr∉h.keys)
    (kept : ∀ i∈h.keys,∀ f : Fin 9, f=0 ∨ f=4 ∨ f=5 → FingerTree.Code.read k i f=FingerTree.Code.read h i f) :
    ∃ slots : Point→List ℕ,Independent slots xs ∧ ∀ c∈xs,Before k slots c := by
  let slots (p) := if hi : p∈L then Classical.choose (stack p hi) else []
  have old (c) (hc : c∈xs) : Stack h c.base (slots c.point) := by
    have mem : c.point∈L := pts ▸ List.mem_map_of_mem hc
    simpa [slots,mem,(data c hc).1] using Classical.choose_spec (stack c.point mem)
  have at_ (c) (hc : c∈xs) : Before k slots c := by
    have s := old c hc
    have alive (i) (hi : i∈c.base::slots c.point) : i∈h.keys := by
      rcases List.mem_cons.mp hi with rfl|slot
      · obtain ⟨_,lk,_⟩ := fetch s.down.1;exact Finmap.mem_of_lookup_eq_some lk
      · obtain ⟨_,lk,_⟩ := fetch (s.bases i slot);exact Finmap.mem_of_lookup_eq_some lk
    refine ⟨⟨s.down.copy (fun i hi => kept i (alive i hi) 5 (by decide)), s.up.copy (fun i hi =>
      kept i (alive i (.tail _ (List.mem_reverse.mp hi))) 4 (by decide)),
      fun i hi => (kept i (alive i (.tail _ hi)) 0 (by decide)).trans (s.bases i hi),s.unique⟩,
      fun overlap => fresh c hc (alive _ overlap),(data c hc).2.1⟩
  exact ⟨slots,independent_of xs slots at_ (fun c hc => (data c hc).2) (pts ▸ nd),at_⟩

end DCH.JoinDelete.Physical.LocatorStack
