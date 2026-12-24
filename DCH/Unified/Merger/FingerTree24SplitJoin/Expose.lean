module

public import DCH.Unified.Merger.FingerTree24SplitJoin.BandSplice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

namespace EdgeGap
variable {h H : ℕ} {side : Bool} {g : Reg} {a f : Rows} (e : EdgeGap side h H)

structure Exposed (a b f : Rows) : Prop where
  disj : b.Disjoint f
  keys : b.keys = e.tree.allAddrs.toFinset
  nd : e.tree.allAddrs.Nodup
  rem : e.outer.NodesStored b e.outer.rootAddr
  branch : e.piece.NodesStored b e.piece.rootAddr
  item : ItemStored b e.old.addr e.sep
  keep : ∀ i, SameLinks a b i

theorem exposeRoot (st : e.tree.NodesStored a e.tree.rootAddr) (nd : e.tree.allAddrs.Nodup)
    (keys : a.keys = e.tree.allAddrs.toFinset) (df : a.Disjoint f) (ld : e.Loaded g) :
    ∃ b, compactHost.exec ⟨g,a ∪ f⟩ = some ⟨g,b ∪ f⟩ ∧ e.Exposed a b f := by
  obtain ⟨ctx,⟨⟨row,hl,hp,_⟩,its,cs⟩⟩ := e.stored st
  rw [e.addr] at hl its cs
  have nd' := e.perm.nodup_iff.mp nd
  obtain ⟨no,np,sep⟩ := List.nodup_append.mp nd'
  obtain ⟨nr,_,mr⟩ := List.nodup_append.mp no
  have apart {x y} (hx : x ∈ e.outer.allAddrs) (hy : y ∈ e.piece.allAddrs) : x ≠ y :=
    sep _ (List.mem_append_left _ hx) _ hy
  have perm := e.ctx.ctxAddrs_plug_perm e.rest
  have np' := perm.nodup_iff.mp nr
  have rm : e.rest.addr ∈ e.outer.allAddrs := perm.mem_iff.mpr (List.mem_append_right _ (root_mem e.rest))
  have rest := (NTree.allAddrs_branch_perm e.rest).nodup_iff.mp (List.nodup_append.mp np').2.1
  rw [List.cons_append,List.nodup_cons] at rest
  obtain ⟨u,ex,d,k,prev,next,par,c0,c1,c2,c3,i0,i1,i2,_,ag⟩ :=
    writeNodeFieldsStep_exec reg5 reg10 reg11 reg12 rNull reg15 reg16 rNull ld.node hl df
  let b := a.insert e.rest.addr u
  have ro : e.outer.NodesStored b e.outer.rootAddr := by
    rw [outer,e.ctx.plug_rootAddr,NPath.NodesStored_plug]
    refine ⟨ctx.congr_ctxAddrs (fun _ hx => ag _ ((List.nodup_append.mp np').2.2 _ hx _ (root_mem e.rest))),
      ⟨u,Finmap.lookup_insert _,?_,c0.trans ld.c0,c1.trans ld.c1,c2.trans ld.c2,?_,
        i0.trans ld.i0,i1.trans ld.i1,?_⟩,?_,?_⟩
    · rw [par,hp,NTree.rootAddr,NTree.rootAddr,e.addr]
    · rw [c3,ld.null,List.getElem?_eq_none (by have := e.arity; have := e.rest.hlen; omega :
        e.rest.children.length ≤ 3)]; rfl
    · rw [i2,ld.null,List.getElem?_eq_none (by have := e.arity; omega : e.rest.items.length ≤ 2)]; rfl
    · intro it hi
      refine (its it (by rw [e.its]; split <;> simp [hi])).congr (ag _ ?_)
      exact fun eq => rest.1 (List.mem_append_left _ (List.mem_map.mpr ⟨it,hi,eq⟩))
    · intro c hc
      refine (cs c (by rw [e.cs]; split <;> simp [hc])).congr fun x hx => ag _ ?_
      exact fun eq => rest.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,eq ▸ hx⟩))
  have pc : e.piece.NodesStored b e.rest.addr :=
    (cs _ (by rw [e.cs]; split <;> simp)).congr fun _ hx => ag _ (apart rm hx).symm
  obtain ⟨r,hr,_⟩ := e.piece.node_row_stored pc
  have wr := exec_write_owned (b := reg7) (f := parentField) (v := reg7) ld.piece hr d
  rw [ld.piece] at wr
  have ke := (keys_insert_of_lookup (r' := Function.update r parentField (.ptr e.piece.rootAddr)) hr).trans k
  refine ⟨_,Step.exec_seq ex wr,disj_of_keys df ke,ke.trans keys,nd,
    ro.congr (fun _ hx => agreeStruct_insert_ne (apart hx (root_mem e.piece))),
    pc.reparent np hr,(e.mid st).congr (agreeStruct_trans (ag _ ?_) (agreeStruct_insert_ne ?_)),
    ?_⟩
  · exact (mr _ rm _ (by simp)).symm
  · exact sep _ (by simp) _ (root_mem e.piece)
  · intro i
    let bd : Border := ⟨a,0,fun _ => []⟩
    have ini : bd.links none a [i] := fun _ _ v hv => ⟨v,hv,rfl,rfl⟩
    exact ((ini.write hl prev next).parent hr) i (by simp)

theorem expose (st : e.tree.NodesStored a e.tree.rootAddr) (nd : e.tree.allAddrs.Nodup)
    (keys : a.keys = e.tree.allAddrs.toFinset) (df : a.Disjoint f)
    (root : g rRoot = .ptr e.tree.rootAddr) (item : g rItem = .ptr e.sep.addr) :
    ∃ b g', (detachPiece side).exec ⟨g,a ∪ f⟩ = some ⟨g',b ∪ f⟩ ∧ e.Exposed a b f ∧
      g' rRoot = .ptr e.first.rootAddr ∧ g' rItem = .ptr e.sep.addr ∧
      g' rKey = .ptr e.second.rootAddr ∧ g' rNull = .nil := by
  obtain ⟨row,hl,hp,_⟩ := e.mid st
  let g0 := Function.update g rNull Word.nil
  let g1 := Function.update g0 reg5 (.ptr e.old.addr)
  have rd := Step.exec_read rItem parentField reg5 (s := ⟨g0,a ∪ f⟩) item (lookup_union_owned hl)
  rw [hp] at rd
  obtain ⟨g2,read,ld⟩ := e.load (f := f) (g := g1) (e.stored st).2 root item rfl rfl
  obtain ⟨b,write,op⟩ := e.exposeRoot st nd keys df ld
  have eq : g2 rRoot = .ptr e.outer.rootAddr := by
    rw [ld.root,tree,outer,e.ctx.plug_rootAddr,e.ctx.plug_rootAddr,NTree.rootAddr,NTree.rootAddr,e.addr]
  cases side <;> refine ⟨b,_,Step.exec_seq (Step.exec_clear _ _) (Step.exec_seq rd
    (Step.exec_seq read (Step.exec_seq write rfl))),op,?_,ld.item,?_,ld.null⟩
  · exact ld.piece
  · exact eq
  · exact eq
  · exact ld.piece

end EdgeGap
