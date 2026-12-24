module

public import DCH.Unified.Merger.FingerTree24SplitJoin.BinaryEdge
public import DCH.Unified.Merger.FingerTree24SplitJoin.Fracture
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def unaryStep : Step R 10 :=
  .seq (writeNodeFieldsStep reg4 reg5 rNull rNull rNull rNull rNull rNull)
    (.write rKey parentField rKey)

namespace BinaryEdge
variable {h H : ℕ} {side : Bool} {g : Reg} {a b c f : Rows} (e : BinaryEdge side h H)

theorem stored (ns : e.tree.NodesStored a e.tree.rootAddr) :
    e.ctx.NodesStored a e.host ∧ ItemStored a e.host e.sep ∧
    e.piece.NodesStored a e.host ∧ e.child.NodesStored a e.host ∧
    ∃ row, a.lookup e.host = some row ∧ row parentField = .ptr (e.ctx.parentOf e.host) ∧
      row (if side then child1Field else child0Field) = .ptr e.piece.rootAddr ∧
      row (if side then child0Field else child1Field) = .ptr e.child.rootAddr := by
  rw [tree,e.ctx.plug_rootAddr,NPath.NodesStored_plug] at ns
  obtain ⟨ctx,⟨⟨r,hl,par,c0,c1,_⟩,its,cs⟩⟩ := ns
  cases side
  · exact ⟨ctx,its _ (by simp [node,fork]),cs _ (by simp [node,fork]),cs _ (by simp [node,fork]),
      r,hl,par,c0,c1⟩
  · exact ⟨ctx,its _ (by simp [node,fork]),cs _ (by simp [node,fork]),cs _ (by simp [node,fork]),
      r,hl,par,c1,c0⟩

structure Unary (a f : Rows) : Prop where
  disj : a.Disjoint f
  keys : a.keys = e.tree.allAddrs.toFinset
  ctx : e.ctx.NodesStored a e.host
  under : UnderFocus.NodesStored a e.host (e.ctx.parentOf e.host) (h := h+1) e.child
  piece : e.piece.NodesStored a e.piece.rootAddr
  item : ItemStored a e.host e.sep
  dl : ∀ i ≤ H, DLLAt a (e.ctx.underLevel i e.host e.child)
  dp : ∀ i ≤ h, DLLAt a (e.piece.levelAt i)
  ir : DLLAt a (e.rem.map Item.addr)
  ip : DLLAt a e.piece.allItemAddrs

theorem unary (ns : e.tree.NodesStored a e.tree.rootAddr)
    (nd : e.tree.allAddrs.Nodup) (keys : a.keys = e.tree.allAddrs.toFinset)
    (df : a.Disjoint f) (gh : g reg4 = .ptr e.host) (gc : g reg5 = .ptr e.child.rootAddr)
    (gp : g rKey = .ptr e.piece.rootAddr) (gn : g rNull = .nil)
    (dl : ∀ i ≤ H, DLLAt a (e.ctx.underLevel i e.host e.child))
    (dp : ∀ i ≤ h, DLLAt a (e.piece.levelAt i))
    (ir : DLLAt a (e.rem.map Item.addr)) (ip : DLLAt a e.piece.allItemAddrs) :
    ∃ b, unaryStep.exec ⟨g,a ∪ f⟩ = some ⟨g,b ∪ f⟩ ∧ e.Unary b f := by
  obtain ⟨ctx,it,pc,ch,row,hl,hp,_⟩ := e.stored ns
  obtain ⟨no,_,sep⟩ := List.nodup_append.mp (e.perm.nodup_iff.mp nd)
  obtain ⟨nr,np,ap⟩ := List.nodup_append.mp no
  have perm := e.ctx.ctxAddrs_under_perm e.host e.child
  have rr := List.nodup_append.mp (perm.nodup_iff.mp nr)
  have hm : e.host ∈ UnderFocus.allAddrs e.host (h := h+1) e.child := List.mem_cons_self ..
  have host : e.host ∈ e.remKeys := perm.mem_iff.mpr (List.mem_append_right _ hm)
  obtain ⟨u,ex,d,k,_,_,par,c0,c1,c2,c3,i0,i1,i2,dll,ag⟩ :=
    writeNodeFieldsStep_exec reg4 reg5 rNull rNull rNull rNull rNull rNull gh hl df
  let z := a.insert e.host u
  have ct : e.ctx.NodesStored z e.host := ctx.congr_ctxAddrs fun _ hx => ag _ (rr.2.2 _ hx _ hm)
  have un : UnderFocus.NodesStored z e.host (e.ctx.parentOf e.host) (h := h+1) e.child :=
    ⟨⟨u,Finmap.lookup_insert _,par.trans hp,c0.trans gc,c1.trans gn,c2.trans gn,c3.trans gn,
      i0.trans gn,i1.trans gn,i2.trans gn⟩,ch.congr fun _ hx => ag _
        (fun eq => (List.nodup_cons.mp rr.2.1).1 (eq ▸ hx))⟩
  have ps : e.piece.NodesStored z e.host := pc.congr fun _ hx => ag _ (ap _ host _ hx).symm
  obtain ⟨r,hr,_⟩ := e.piece.node_row_stored ps
  have wr := exec_write_owned (b := rKey) (f := parentField) (v := rKey) gp hr d
  rw [gp] at wr
  have ke := (keys_insert_of_lookup (r' := Function.update r parentField (.ptr e.piece.rootAddr)) hr).trans k
  have pr := root_mem e.piece
  refine ⟨_,Step.exec_seq ex wr,disj_of_keys df ke,ke.trans keys,
    ct.congr_ctxAddrs (fun _ hx => agreeStruct_insert_ne (ap _
      (perm.mem_iff.mpr (List.mem_append_left _ hx)) _ pr)),
    UnderFocus.NodesStored.congr un (fun _ hx => agreeStruct_insert_ne (ap _
      (perm.mem_iff.mpr (List.mem_append_right _ hx)) _ pr)),ps.reparent np hr,
    it.congr (agreeStruct_trans (ag _ (sep _ (List.mem_append_left _ host) _ (by simp)).symm)
      (agreeStruct_insert_ne (sep _ (List.mem_append_right _ pr) _ (by simp)).symm)),
    fun i hi => (dll _ (dl i hi)).congr_insert_struct hr (by decide),
    fun i hi => (dll _ (dp i hi)).congr_insert_struct hr (by decide),
    (dll _ ir).congr_insert_struct hr (by decide),(dll _ ip).congr_insert_struct hr (by decide)⟩

end BinaryEdge
