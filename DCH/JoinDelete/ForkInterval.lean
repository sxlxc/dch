module

public import DCH.JoinDelete.ForkChecked
import Mathlib.Tactic

/-! Recover the exact physical cut in a fork's level list from a tombstone
cursor and the current geometric interval. The root and links determine
the list, including cell identities and point-bearing base rows. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice
open scoped Classical

private theorem cells_determined {h : Storage} {f : Fin 9} {xs ys : List Cell}
    (a : Chain h f xs) (b : Chain h f ys) (eq : head xs=head ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [head]
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      have addr : x.addr=y.addr := Word.ptr.inj eq
      obtain ⟨r,lk,ba,link,br,rest⟩ := a
      obtain ⟨t,tk,bb,next,bt,tail⟩ := b
      rw [←addr,lk] at tk
      obtain rfl := Option.some.inj tk
      have base := Word.ptr.inj (ba.symm.trans bb)
      obtain ⟨xb,xl,xx,xy⟩ := br
      obtain ⟨yb,yl,yx,yy⟩ := bt
      rw [←base,xl] at yl
      obtain rfl := Option.some.inj yl
      have point := Prod.ext (Word.scalar.inj (xx.symm.trans yx)) (Word.scalar.inj (xy.symm.trans yy))
      have same : x=y := by cases x;cases y; simp_all
      rw [same,ih rest tail (link.symm.trans next)]

theorem thread_determined {h : Storage} {node : ℕ} {xs ys : List Cell} (a : Thread h node xs)
    (b : Thread h node ys) : xs=ys := by
  apply cells_determined a.cells b.cells
  have eq := Option.some.inj (a.forward.1.symm.trans b.forward.1)
  cases xs <;> cases ys <;> exact eq

private theorem cut_map {xs : List Cell} {seen ps : List Point} {p : Point}
    (eq : xs.map Cell.point=seen++p::ps) :
    ∃ front v pending,xs=front++v::pending ∧ v.point=p ∧ pending.map Cell.point=ps := by
  induction seen generalizing xs with
  | nil =>
    cases xs with
    | nil => cases eq
    | cons x xs => obtain ⟨p,ps⟩ := List.cons.inj eq;exact ⟨[],x,xs,rfl,p,ps⟩
  | cons q seen ih =>
    cases xs with
    | nil => cases eq
    | cons x xs =>
      obtain ⟨_,eq⟩ := List.cons.inj eq
      obtain ⟨fr,v,pending,rfl,pt,ps⟩ := ih eq
      exact ⟨x::fr,v,pending,rfl,pt,ps⟩

theorem Active.cut {d node low high pivot heap} {a : TraversalState σ} {p ps shell}
    (active : Active d node low high pivot heap a)
    (scope_ : ∃ seen, UpperChain a.store=(low.map Cell.point++seen)++(p::ps)++high.map Cell.point)
    (here : TombstoneFlush.Occurs heap node p shell) :
    ∃ front v pending, Thread heap node ((low++front)++v::(pending++high)) ∧
      v.point=p ∧ v.addr=shell ∧ pending.map Cell.point=ps ∧
      (∀ c∈front++pending,c.base=d.base c.point) ∧
      UpperChain a.store=(low++front).map Cell.point++v.point::(pending++high).map Cell.point := by
  obtain ⟨xs,thread,points,base⟩ := active.segment
  obtain ⟨seen,eq⟩ := scope_
  have bare : xs.map Cell.point=seen++p::ps := by
    have id := points.trans eq
    rw [List.map_append,List.map_append] at id
    simpa [List.append_assoc] using List.append_cancel_right id
  obtain ⟨front,v,pending,rfl,pt,tail⟩ := cut_map bare
  obtain ⟨other,c,elsewhere,hc,hp,ha⟩ := here
  obtain rfl := thread_determined thread elsewhere
  have nodup : ((low++(front++v::pending)++high).map Cell.point).Nodup := points.symm ▸
    ((upperChain_increasing a.store).imp fun h e => h.ne (congrArg Prod.fst e))
  have same := List.inj_on_of_nodup_map nodup hc (show v∈low++(front++v::pending)++high by simp) (hp.trans pt.symm)
  refine ⟨front,v,pending,by simpa [List.append_assoc] using thread,pt,same ▸ ha,tail,?_,by simpa [List.append_assoc] using points.symm⟩
  intro c member
  apply base
  rcases List.mem_append.mp member with l|r
  · exact List.mem_append_left _ l
  · exact List.mem_append_right _ (.tail _ r)

theorem span_of_thread {h d live node} (pre xs post : List Cell)
    (tree : Thread h node (pre++xs++post))
    (bases : ∀ c∈xs,c.base=d.base c.point)
    (flags : ∀ c∈xs,FingerTree.Code.read h (d.base c.point) 3=some (flag (d.base c.point) (!live c.point))) :
    TombstoneFlush.Span h d live node (ptr (headAddr post)) (xs.map Cell.point) (firstWord xs (headAddr post)) := by
  have all_ : Links h 1 ((node::pre.map Cell.addr)++(xs.map Cell.addr++post.map Cell.addr)) .nil := by
    simpa using tree.forward
  have links := ((links_append ..).mp ((links_append ..).mp all_).2).1
  have nd : ((node::pre.map Cell.addr)++xs.map Cell.addr++post.map Cell.addr).Nodup := by simpa using tree.unique
  rw [←nextAt_head]
  apply span_of_links xs (fun c hc => ⟨_,c,tree,by simp [hc],rfl,rfl⟩) (by simpa only [lastWord_head] using links) _ _ flags
  · intro c hc
    cases eq : headAddr post with
    | none => simp [ptr]
    | some i =>
      intro same
      have addr := Word.ptr.inj (by simpa [ptr] using same : Word.ptr c.addr=.ptr i)
      exact (List.nodup_append.mp nd).2.2 c.addr (List.mem_append_right _ (List.mem_map_of_mem hc)) i (headAddr_mem eq) addr
  · intro c hc
    rw [←bases c hc];exact (SourceSplice.Chain.hasPayload tree.cells (by simp [hc])).1

end DCH.JoinDelete.Physical.ForkPath
