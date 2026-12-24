module

public import DCH.Unified.Merger.DirectLinks.Seal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

def hullStart : Step regs 10 := .seq (.copy 19 10) (.clear 11)

def wireDirectLinksRoutine : Code := .seq 8 Paint.both
  (.seq 8 Merge.loop (.seq 8 (hullStart.toRoutine 8) Hull.loop))

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {s : State} {h f out : Rows 10} {xs ys : List Site} {ads : List ℕ}

theorem wire_runs (fresh : Fresh d dir I loc phi h xs ys) (heap : s.heap = h ∪ f)
    (top : s.reg 9 = .ptr dir) :
    ∃ t g, wireDirectLinksRoutine.Runs s t (72*(1+I.left.length+I.right.length)) s.size ∧
      t.heap = g ∪ f ∧ g.keys = h.keys ∧ DirectLocatorInv d dir I loc phi g ∧
      t.reg 9 = .ptr dir ∧ t.reg 0 = s.reg 0 := by
  obtain ⟨u,g,one,hu,p,left,right,vis,nil,root,packet⟩ := Paint.both_runs fresh heap top
  obtain ⟨v,k,two,hv,e,save⟩ := Merge.loop_runs (fresh.merge p) hu left right nil
  let w := (v.put 10 (v.reg 19)).put 11 .nil
  have enter : (hullStart.toRoutine 8).Runs v w 3 v.size :=
    (Step.sound _ _ (by simp [hullStart,Step.exec,w])).1
  have tr := fresh.trail p (g:=k) ⟨e.keys,e.other,fun i j _ n => e.keep i j n⟩
  have nd := (Tie.Book.nodup I).map_on (fun _ m _ n => LocatorTable.injOn fresh.rep.valid_loc m n)
  obtain ⟨t,j,three,ht,u',keep,top'⟩ := Hull.loop_runs (s:=w) tr nd hv
    ((save 19 (by decide)).trans vis) ((save 8 (by decide)).trans nil) (.inl rfl)
  have x : xs.length = I.left.length := by simpa [Inputs.side] using congrArg List.length fresh.left.points
  have y : ys.length = I.right.length := by simpa [Inputs.side] using congrArg List.length fresh.right.points
  have sub : I.visible.toFinset ⊆ I.points :=
    fun _ m => Tie.visible_point (List.mem_toFinset.mp m)
  have len := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
  rw [List.toFinset_card_of_nodup (Tie.Book.nodup I)] at len
  have su := one.output_size
  have sv := two.output_size
  have sw := enter.output_size
  refine ⟨t,j,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 enter
    three))).mono (by rw [List.length_map];omega) (by omega),ht,
    u'.keys.trans (e.keys.trans p.keys),fresh.finish p e u',
    top'.trans ((save 9 (by decide)).trans root),keep.trans ((save 0 (by decide)).trans packet)⟩

theorem wireDirectLinksRoutine_runs (fresh : Fresh d dir I loc phi h xs ys)
    (heap : s.heap = h ∪ out ∪ f) (df : h.Disjoint f) (sep : h.Disjoint out)
    (keys : out.keys = ads.toFinset) (top : s.reg 9 = .ptr dir)
    (pkt : ReportPacket10 d s.heap loc (s.reg 0) I.visible ads) :
    ∃ t g, wireDirectLinksRoutine.Runs s t (72*(1+I.left.length+I.right.length)) s.size ∧
      t.heap = g ∪ out ∪ f ∧ g.keys = h.keys ∧ g.Disjoint f ∧ g.Disjoint out ∧
      t.reg 9 = .ptr dir ∧ DirectLocatorInv d dir I loc phi g ∧
      ReportPacket10 d t.heap loc (t.reg 0) I.visible ads := by
  rw [rows_union_assoc] at heap
  obtain ⟨t,g,run,ht,kg,rep,ptr,save⟩ := wire_runs fresh heap top
  have sub (i) (m : i ∈ g) : i ∈ h := Finmap.mem_keys.mp (kg ▸ Finmap.mem_keys.mpr m)
  refine ⟨t,g,run,ht.trans (rows_union_assoc ..).symm,kg,
    fun i m => df i (sub i m),fun i m => sep i (sub i m),ptr,rep,?_⟩
  rw [save]
  apply Report.movePacket pkt
  intro i m
  have mem : i ∈ out := Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
  have miss : i ∉ h := fun k => sep _ k mem
  rw [ht,heap,Finmap.lookup_union_right (fun k => miss (sub _ k)),Finmap.lookup_union_right miss]

end DCH.Unified.Merger.DirectLinks
