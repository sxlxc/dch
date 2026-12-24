module

public import DCH.Unified.Merger.DirectLinks.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

def changeCode (side : Bool) : Code := .seq 8 ((selectSide side).toRoutine 8)
  (.seq 8 (capture.toRoutine 8) (.seq 8 ((Link.replaceChain side).bank 64) (sourceCode side)))

def Spliced (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (side : Bool) (p : Point) (L : List Point) (h f : Rows 10) (pkt : Word) (t : State) :=
  ∃ root xs ys a chain rest ls rs k bs, View d dir I loc side h root xs ys ∧
    a ∈ xs ∧ a.point = p ∧ h = chain ∪ rest ∧ chain.Disjoint rest ∧
    Gap I side p L chain a.node ls rs ∧ Keeps h rest root xs ys ∧
    Bypass.Paired k (MergerInit.source (I.replace side p L) side) (ls ++ bs ++ rs) ∧
    bs.length = L.length ∧ k.Disjoint (rest ∪ f) ∧ rest.Disjoint f ∧
    (∀ i ∈ bs, i ∉ chain) ∧ a.node ∉ k ∪ (rest ∪ f) ∧
    Window h (loc.locate p) root pkt a ls rs t ∧
    Edited d side L rest (k ∪ f) root (loc.locate p) xs ys a (p ∈ I.side (!side))
      (t.base (R:=16) (K:=64)) (t.extra (R:=16) (K:=64))

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {side : Bool}
    {p : Point} {L : List Point} {h f : Rows 10} {s : State} {ads : List ℕ}

theorem change_runs (rep : DirectLocatorInv d dir I loc phi h)
    (edit : LegalReplace I side p L) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (stored : DirStored10 d f (I.points ∪ L.toFinset))
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d f (s.reg 1) L ads) :
    ∃ t, (changeCode side).Runs s t (71*L.length+161) (s.size+3*L.length) ∧
      t.reg 9 = .ptr dir ∧ Spliced d dir I loc side p L h f (s.reg 1) t := by
  obtain ⟨root,xs,ys,path,v,raw,o,lane⟩ := rep.view side
  obtain ⟨a,u,ma,rfl,go,sel⟩ := v.select_runs path rep.legal edit.present edit.exposed heap top cur
  obtain ⟨chain,rest,ls,rs,split,dis,gap,keep⟩ := v.gap o lane rep.legal ma L
  obtain ⟨_,rd,_⟩ := rep.locator_base a.point edit.exposed
  obtain ⟨w,cap,hw,node,pack,root',win⟩ := capture_runs v gap split sel heap cur ⟨_,rd⟩ ma
  have hf := heap
  rw [split,rows_union_assoc] at hf
  have df := sep
  rw [split,rows_disjoint_union_left] at df
  obtain ⟨z,k,bs,run,save,hz,dk,gone,pair,len,new⟩ :=
    gap.run (s:=w.base (R:=16) (K:=64)) (hw.trans hf) (rows_disjoint_union_right.mpr ⟨dis,df.1⟩)
      node (extendDir df.2 stored) (Link.extendPacket df.2 (pack.symm ▸ pkt))
  let y := z.extend (w.extra (R:=16) (K:=64))
  have lift := (Link.replaceChain side).bank_runs (w.extra (R:=16) (K:=64)) run
  rw [Store.extend_base] at lift
  obtain ⟨kr,kf⟩ := rows_disjoint_union_right.mp dk
  have hy : y.heap = rest ∪ (k ∪ f) := hz.trans (Splice.swap kr)
  have pick := v.choose keep rep.legal ma edit.exposed
  obtain ⟨t,last,pt,wnd,res⟩ := source_runs (s:=y) (win.bank z) pick
    (keep _ (.inr (Merge.in_addresses a (List.mem_append_left _ ma)).1)) hy
    (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm kr,df.2⟩) (extendDir kf stored)
    (Link.extendPacket kf pkt)
  have low (i : Fin 16) : y.reg (Fin.castAdd 64 i) = z.reg i := by simp [y,Store.extend]
  have sy : y.size ≤ w.size+L.length := run.output_size
  have su := go.output_size
  have sw := cap.output_size
  rw [hz] at gone
  refine ⟨t,?_,pt.trans ((low 9).trans (save.trans (root'.trans top))),root,xs,ys,a,
    chain,rest,ls,rs,k,bs,v,ma,rfl,split,dis,gap,keep,pair,len,dk,df.2,new,gone,wnd,res⟩
  have exec := Routine.seq_runs 8 go (Routine.seq_runs 8 cap (Routine.seq_runs 8 lift last))
  exact exec.mono (by omega) (by have e : (w.base (R:=16) (K:=64)).size = w.size := rfl;omega)

end DCH.Unified.Merger.DirectLinks
