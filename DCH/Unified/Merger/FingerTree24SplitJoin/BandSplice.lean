module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Replace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

namespace Band
variable {d : ℕ} {x y z v : Band d} {a b c f u : Rows}

variable {A B : ℕ} {l : NTree A} {r : NTree B} {m : Item} {g : Reg}

def triple (d : ℕ) (l : NTree A) (m : Item) (r : NTree B) :=
  tree d l ++ single d m ++ tree d r

theorem splice (h : (x ++ triple d l m r ++ z).Live a) (df : a.Disjoint f)
    (eq : min A B = d) {side : Bool} (order : if side then A ≤ B else B ≤ A)
    (gl : g rRoot = .ptr l.rootAddr) (gr : g reg4 = .ptr r.rootAddr)
    (gm : g reg6 = .ptr m.addr) (gn : g rNull = .nil) :
    ∃ (N : ℕ) (t : NTree N) (b : Rows) (g' : Reg) (w : ℕ),
      (spliceLinked side).Runs ⟨g,a ∪ f⟩ ⟨g',b ∪ f⟩ w ((b ∪ f).keys.card + 1) ∧
      b.Disjoint f ∧ (x ++ tree d t ++ z).Live b ∧ t.inOrder = sequenceOf l m r ∧
      max A B ≤ N ∧ N ≤ max A B + 1 ∧ g' rRoot = .ptr t.rootAddr ∧
      (∀ i, Pinned i → g' i = g i) ∧
      w + C_pot_split * t.credit ≤ C_pot_split * (l.credit + r.credit) + spliceCost := by
  obtain ⟨b,u,ab,db,du,ob,ku⟩ := h.focus df
  have got : Adjacent l m r b (u ∪ f) := by
    refine ⟨db,ob.keys,ob.nd,ob.sorted,ob.stored.1.1.1,ob.stored.2.1,ob.stored.1.2,?_⟩
    intro i hi
    rw [eq] at hi
    rcases (show A < i ∨ B < i by omega) with lt|lt
    · rw [l.levelAt_gt lt,List.nil_append]
      exact ob.stored.2.2 _ hi
    · rw [r.levelAt_gt lt,List.append_nil]
      exact ob.stored.1.1.2 _ hi
  have ct : Contact b (l.levelAt (min A B)) (r.levelAt (min A B)) := by
    rw [eq]
    have dl := h.levels d le_rfl
    have link : Contact a (l.levelAt d) (r.levelAt d) := by
      apply contact_of_list (pre := x.level d) (suf := z.level d)
      simpa only [triple,level_append,tree,single,List.append_nil] using dl
    intro i j hi hj
    obtain ⟨⟨p,hp,np⟩,q,hq,pq⟩ := link i j hi hj
    have il : i ∈ (triple d l m r).keys := List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (node_mem (List.mem_of_getLast? hi))))
    have jr : j ∈ (triple d l m r).keys := List.mem_append_right _
      (List.mem_append_right _ (node_mem (List.mem_of_head? hj)))
    exact ⟨⟨p,(restrict_rows ab ob.keys il).trans hp,np⟩,q,(restrict_rows ab ob.keys jr).trans hq,pq⟩
  obtain ⟨s,c,root,phi,w,run,hh,dc,rt,model,hw,_,save⟩ :=
    openSplice_runs order got ct gl gr gm gn
  obtain ⟨N,t,rfl,ord,nd,_,kc,ns,it,dl,rfl,lo,hi⟩ := model
  have lv (i : ℕ) (le : i ≤ d) : t.levelAt i = l.levelAt i ++ r.levelAt i ∧
      ∀ j ∈ t.levelAt i, SameLinks b c j := by
    have upper : i ≤ N := by omega
    simpa only [Border.links,seam,eq,le,↓reduceIte] using dl i upper
  have rep : Replaces (triple d l m r) (tree d t) b c := by
    refine ⟨kc,nd,⟨ns,?_⟩,ord,?_,?_,?_⟩
    · intro i gt
      by_cases hi : i ≤ N
      · exact (Border.closed (show (seam b l r).height < i by simp [seam,eq,gt])).mp (dl i hi)
      rw [t.levelAt_gt (by omega : N < i)]
      intro k hk; simp at hk
    · intro i li; simpa [triple,tree,single] using (lv i li).1
    · change ∀ j ∈ (sequenceOf l m r).map Item.addr, SameLinks b c j
      rw [← ord]; exact it
    · intro i li
      have e := (lv i li).2
      rw [(lv i li).1] at e
      simpa [triple,tree,single] using e
  obtain ⟨dc',cf⟩ := (Finmap.disjoint_union_right ..).mp dc
  have live := h.replace ab ((Finmap.disjoint_union_right ..).mp db).1 ob.keys ku rep dc'
  have st : s = ⟨s.reg,c ∪ u ∪ f⟩ := by rw [Finmap.union_assoc,← hh]
  rw [← Finmap.union_assoc,← ab,st] at run
  exact ⟨N,t,c ∪ u,s.reg,w,run,(Finmap.disjoint_union_left ..).mpr ⟨cf,du⟩,
    live,ord,lo,hi,rt,save,hw⟩

end Band
