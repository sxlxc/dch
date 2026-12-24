module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Unary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def selectChild (side : Bool) : Step R 10 :=
  .seq (.read rItem parentField reg4) (.read reg4 (if side then child1Field else child0Field) reg4)

def readSibling (side : Bool) : Step R 10 :=
  .seq (.seq (.copy reg4 rKey) (.clear rNull))
    (.seq (.read rItem parentField reg4) (.read reg4 (if side then child0Field else child1Field) reg5))

def dropChild (side : Bool) : Prog24 :=
  Routine.seq rGuard ((selectChild side).toRoutine rGuard)
    (Routine.seq rGuard isolateRoutine ((Step.seq (readSibling side) (.seq cutItems unaryStep)).toRoutine rGuard))

namespace BinaryEdge
variable {h H : ℕ} {side : Bool} {g : Reg} {a b c f : Rows} (e : BinaryEdge side h H)

theorem select (st : e.tree.NodesStored a e.tree.rootAddr) (gm : g rItem = .ptr e.sep.addr) :
    ∃ g', (selectChild side).exec ⟨g,a ∪ f⟩ = some ⟨g',a ∪ f⟩ ∧
      g' reg4 = .ptr e.piece.rootAddr ∧ g' rRoot = g rRoot ∧ g' rItem = .ptr e.sep.addr := by
  obtain ⟨_,⟨r,hl,hp,_⟩,_,_,u,hu,_,pc,_⟩ := e.stored st
  let z := Function.update g reg4 (r parentField)
  exact ⟨_,Step.exec_seq (Step.exec_read rItem parentField reg4 (s := ⟨g,a ∪ f⟩) gm (lookup_union_owned hl))
    (Step.exec_read reg4 _ reg4 (s := ⟨z,a ∪ f⟩) hp (lookup_union_owned hu)),pc,rfl,gm⟩

structure Ready (g : Reg) : Prop where
  root : g rRoot = .ptr (e.ctx.rootOf e.host)
  item : g rItem = .ptr e.sep.addr
  piece : g rKey = .ptr e.piece.rootAddr
  host : g reg4 = .ptr e.host
  null : g rNull = .nil
  pay : g rPay = optPtr (e.afterItems.map Item.addr).head?
  prev : g reg21 = optPtr (e.beforeItems.map Item.addr).getLast?

theorem read (st : e.tree.NodesStored a e.tree.rootAddr) (gm : g rItem = .ptr e.sep.addr)
    (gp : g reg4 = .ptr e.piece.rootAddr) :
    ∃ g', (readSibling side).exec ⟨g,a ∪ f⟩ = some ⟨g',a ∪ f⟩ ∧
      g' reg4 = .ptr e.host ∧ g' reg5 = .ptr e.child.rootAddr ∧ g' rRoot = g rRoot ∧
      g' rItem = .ptr e.sep.addr ∧ g' rKey = .ptr e.piece.rootAddr ∧ g' rNull = .nil := by
  obtain ⟨_,⟨r,hl,hp,_⟩,_,_,u,hu,_,_,ch⟩ := e.stored st
  let z := Function.update (Function.update g rKey (g reg4)) rNull Word.nil
  let w := Function.update z reg4 (r parentField)
  exact ⟨_,Step.exec_seq (Step.exec_seq (Step.exec_copy _ _ _) (Step.exec_clear _ _))
    (Step.exec_seq (Step.exec_read rItem parentField reg4 (s := ⟨z,a ∪ f⟩) gm (lookup_union_owned hl))
      (Step.exec_read reg4 _ reg5 (s := ⟨w,a ∪ f⟩) hp (lookup_union_owned hu))),hp,ch,rfl,gm,gp,rfl⟩

theorem sublevel {i x : ℕ} (hx : x ∈ e.ctx.underLevel i e.host e.child) :
    x ∈ e.tree.levelAt i := by
  by_cases le : i ≤ h+1
  · rw [tree,e.ctx.plug_levelAt_le _ le]
    by_cases eq : i = h+1
    · subst i; rw [e.node.levelAt_self]
      have rt : e.node.rootAddr = e.host := by cases side <;> rfl
      simpa [NPath.underLevel,UnderFocus.levelAt,rt] using hx
    simp only [NPath.underLevel,le,↓reduceIte,UnderFocus.levelAt,eq,List.mem_append] at hx
    cases side <;> simp [node,fork,NTree.levelAt,eq] <;> tauto
  · rw [tree,e.ctx.plug_levelAt_gt _ (by omega)]
    simpa [NPath.underLevel,le] using hx

theorem drop (ns : e.tree.NodesStored a e.tree.rootAddr) (nd : e.tree.allAddrs.Nodup)
    (keys : a.keys = e.tree.allAddrs.toFinset) (di : DLLAt a e.tree.allItemAddrs)
    (dl : ∀ i ≤ H, DLLAt a (e.tree.levelAt i)) (df : a.Disjoint f)
    (gr : g rRoot = .ptr e.tree.rootAddr) (gm : g rItem = .ptr e.sep.addr) :
    ∃ b g', (dropChild side).Runs ⟨g,a ∪ f⟩ ⟨g',b ∪ f⟩ (24 * (h+1) + 60) (a ∪ f).keys.card ∧
      e.Unary b f ∧ e.Ready g' := by
  obtain ⟨u,ex,pc,root,it⟩ := e.select (f := f) ns gm
  obtain ⟨b,v,run,cut,cur,rv,mv⟩ := isolateRoutine_runs (g := u) e.focus e.onSide df ns nd dl di pc
  obtain ⟨w,rd,ho,ch,rw',mw,kw,nw⟩ := e.read (f := f) cut.nodes (mv.trans it) cur
  have eq : e.tree.allItemAddrs = e.beforeItems.map Item.addr ++ e.sep.addr :: e.afterItems.map Item.addr := by
    simp [NTree.allItemAddrs,e.order]
  have nx : e.beforeItems.map Item.addr ≠ [] := by
    cases side <;> simp [beforeItems,e.rem_ne,e.piece.inOrder_nonempty]
  have ny : e.afterItems.map Item.addr ≠ [] := by
    cases side <;> simp [afterItems,e.rem_ne,e.piece.inOrder_nonempty]
  obtain ⟨c,z,ci,fr,pay,prev,keep⟩ := cutItems_exec cut.disj mw nw nx ny
    (by rw [← eq]; exact (List.nodup_append.mp nd).1) (by rw [← eq]; exact cut.items)
  have same (i x : ℕ) (hx : x ∈ e.tree.levelAt i) : c.lookup x = b.lookup x := by
    apply fr.other
    rw [← eq]
    exact fun m => nodup_ne_of_mem_lr nd m (node_mem hx) rfl
  have lv (i : ℕ) (hi : i ≤ H) := dllAt_of_lookup_eq_on (e.levels cut i hi)
    (fun _ hx => same i _ (e.sublevel hx))
  have pv (i : ℕ) (hi : i ≤ h) : DLLAt c (e.piece.levelAt i) := by
    refine dllAt_of_lookup_eq_on (cut.branch i hi) fun x hx => same i x ?_
    rw [← e.focus.plug,e.focus.ctx.plug_levelAt_le _ hi]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  have order : DLLAt c (e.rem.map Item.addr) ∧ DLLAt c e.piece.allItemAddrs := by
    cases side
    · exact ⟨fr.right,fr.left⟩
    · exact ⟨fr.left,fr.right⟩
  have tie : z reg4 = .ptr e.host := (keep _ (by decide) (by decide)).trans ho
  have key : z rKey = .ptr e.piece.rootAddr := (keep _ (by decide) (by decide)).trans kw
  have nil : z rNull = .nil := (keep _ (by decide) (by decide)).trans nw
  obtain ⟨d,commit,post⟩ := e.unary (cut.nodes.congr fun i _ => fr.fields i) nd
    (fr.keys.trans (cut.keys.trans keys)) fr.disj tie ((keep _ (by decide) (by decide)).trans ch)
    key nil lv pv order.1 order.2
  have last := Step.exec_seq rd (Step.exec_seq ci commit)
  have full := Routine.seq_runs rGuard ((selectChild side).sound rGuard ex).1
    (Routine.seq_runs rGuard run ((Step.seq (readSibling side) (.seq cutItems unaryStep)).sound rGuard last).1)
  refine ⟨d,z,full.mono ?_ ?_,post,?_,(keep _ (by decide) (by decide)).trans mw,key,tie,nil,pay,prev⟩
  · have co : (selectChild side).cost + 1 + 9 + 1 +
        (Step.seq (readSibling side) (.seq cutItems unaryStep)).cost ≤ 60 := by cases side <;> decide
    omega
  · have al : (Step.seq (readSibling side) (.seq cutItems unaryStep)).allocs = 0 := by cases side <;> rfl
    have az : (selectChild side).allocs = 0 := rfl
    simp [Store.size,az,al,Finmap.keys_union,cut.keys]
  · rw [keep _ (by decide) (by decide),rw',rv,root,gr,tree,e.ctx.plug_rootAddr]
    cases side <;> rfl

end BinaryEdge
