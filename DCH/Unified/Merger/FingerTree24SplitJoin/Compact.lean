module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Shift
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def compactHost : Step R 10 :=
  .seq (writeNodeFieldsStep reg5 reg10 reg11 reg12 rNull reg15 reg16 rNull)
    (.write reg7 parentField reg7)

namespace EdgeGap
variable {h H : ℕ} {side : Bool} {g : Reg} {a f : Rows} (e : EdgeGap side h H)

theorem stored (st : e.tree.NodesStored a e.tree.rootAddr) :
    e.ctx.NodesStored a e.rest.addr ∧ e.old.NodesStored a (e.ctx.parentOf e.old.rootAddr) := by
  rw [tree,e.ctx.plug_rootAddr,NPath.NodesStored_plug] at st
  rw [← e.addr]
  exact st

theorem mid (st : e.tree.NodesStored a e.tree.rootAddr) : ItemStored a e.old.addr e.sep :=
  (e.stored st).2.2.1 _ (by rw [e.its]; split <;> simp)

structure Opened (b f : Rows) : Prop where
  disj : b.Disjoint f
  keys : b.keys = e.tree.allAddrs.toFinset
  nd : e.tree.allAddrs.Nodup
  rem : e.outer.NodesStored b e.outer.rootAddr
  branch : e.piece.NodesStored b e.piece.rootAddr
  item : ItemStored b e.old.addr e.sep
  items : DLLAt b e.tree.allItemAddrs
  levels : ∀ i, DLLAt b (e.tree.levelAt i)

theorem compact (st : e.tree.NodesStored a e.tree.rootAddr) (nd : e.tree.allAddrs.Nodup)
    (keys : a.keys = e.tree.allAddrs.toFinset) (items : DLLAt a e.tree.allItemAddrs)
    (levels : ∀ i ≤ H, DLLAt a (e.tree.levelAt i)) (df : a.Disjoint f) (ld : e.Loaded g) :
    ∃ b, compactHost.exec ⟨g,a ∪ f⟩ = some ⟨g,b ∪ f⟩ ∧ e.Opened b f := by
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
  obtain ⟨u,ex,d,k,_,_,par,c0,c1,c2,c3,i0,i1,i2,dll,ag⟩ :=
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
    (dll _ items).congr_insert_struct hr (by decide),?_⟩
  · exact (mr _ rm _ (by simp)).symm
  · exact sep _ (by simp) _ (root_mem e.piece)
  · exact fun i => (dll _ (all_levels _ _ levels i)).congr_insert_struct hr (by decide)

end EdgeGap
