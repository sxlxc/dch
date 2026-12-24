module

public import DCH.Unified.Merger.MergerInit.Access
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

theorem Piles.above {base h g : Rows 10} {xs} (a : Piles base h xs) (d : g.Disjoint h) :
    g.Disjoint base ∧ Piles (g ∪ base) (g ∪ h) xs := by
  induction a with
  | nil => exact ⟨d,.nil⟩
  | cons sep l _ ih =>
    rw [rows_disjoint_union_right] at d
    obtain ⟨z,p⟩ := ih d.2
    rw [← rows_union_assoc,rows_union_comm d.1,rows_union_assoc]
    exact ⟨z,.cons (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm d.1,sep⟩) l p⟩

theorem Packed.Lists.read {g h : Rows 10} {ls} (x : Packed.Lists ∅ g ls) (inc : HeapSub g h) :
    ∀ z ∈ ls, Native.Reads h z.1 z.2 := by
  induction x with
  | nil => simp
  | cons d a _ ih =>
    intro z mem;rcases List.mem_cons.mp mem with rfl|m
    · exact Native.readTape a (fun _ _ l => inc _ _
        ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l)).trans l))
    exact ih (fun _ _ l => inc _ _ (under d l)) z m

theorem Packed.Lists.piles {g : Rows 10} {ls} (x : Packed.Lists ∅ g ls) :
    Piles ∅ g (ls.map (fun z => (z.1,2))) := by
  induction x with
  | nil => exact .nil
  | cons d l _ ih => exact .cons d l.list ih

namespace Pipeline

abbrev Width := Count+32
def old (i : Fin 48) := Fin.castAdd 32 (port i)
def node (i : Fin 10) := Banks.right Count 32 (Native.port i)
def wires : List (Connect.Link Count 32) :=
  [(archive (Packed.wReg Packed.bandOut),26),(archive (Packed.wReg Packed.cutOut),27),
   (archive (Packed.eReg Packed.bandOut),28),(archive (Packed.eReg Packed.cutOut),29)]
def stagedSlots : Slots Count :=
  [(archive (Packed.wReg Packed.bandOut),2),(archive (Packed.wReg Packed.cutOut),2),
   (archive (Packed.eReg Packed.bandOut),2),(archive (Packed.eReg Packed.cutOut),2)]
def releaseSlots := leftSlots 32 (temp ++ stagedSlots)
def materialize := Connect.link stage Native.graph 8 wires

structure Ready (d : Directory) (I : Inputs) (frame : Rows 10)
    (r : Fin Width → Word) (h : Rows 10) : Prop where
  geom : Family.Geometry I
  rows : ∃ root loc base extra out ads,
    r (old 9) = .ptr root ∧ Sources d root I loc base ∧
    Native.Data I (fun i => r (node i)) extra ∧
    base.Disjoint extra ∧ h = base ∪ extra ∪ (out ∪ frame) ∧
    (base ∪ extra).Disjoint (out ∪ frame) ∧ out.Disjoint frame ∧
    out.keys = ads.toFinset ∧ ads.Nodup ∧
    ReportPacket10 d out loc (r (old 0)) I.visible ads

structure Materialized (d : Directory) (I : Inputs) (frame : Rows 10) (s : Store Width 10) : Prop where
  rows : ∃ h, Ready d I frame s.reg h ∧ Piles h s.heap (heads s.reg releaseSlots)

private theorem load {I : Inputs} {s : Store Count 10} {e : Rows 10}
    (b : Fin 32 → Word) (l : Packed.Lists ∅ e (Packed.view I (fun i => s.reg (archive i))))
    (inc : HeapSub e s.heap) :
    let n := 1+I.left.length+I.right.length
    ∃ t, Native.graph.Runs ⟨Connect.load s.reg b wires,s.heap⟩ (t.mem s.heap)
      (13242*n) (s.size+496*n) ∧ t.g.Disjoint s.heap ∧ Native.Data I (Native.hdr t) t.g := by
  have rd := l.read inc
  apply Native.graph_runs
  all_goals
    simp +decide [Connect.load,wires]
    exact rd (_,_) (by simp [Packed.view,Packed.bandCells,Packed.cutCells])

theorem convert {d : Directory} {I : Inputs} {frame : Rows 10} {s : Store Count 10}
    (b : Fin 32 → Word) (p : Staged d I frame s) :
    let n := 1+I.left.length+I.right.length
    ∃ t, Native.graph.Runs ⟨Connect.load s.reg b wires,s.heap⟩ t (13242*n) (s.size+496*n) ∧
      Materialized d I frame (Banks.store s.reg t.reg t.heap) := by
  obtain ⟨h,a,st⟩ := p.rows
  obtain ⟨root,loc,base,e,out,ads,ptr,src,l,sep,eq,df,ofr,keys,nd,pkt⟩ := a.rows
  rw [rows_union_comm sep,rows_union_assoc] at eq
  rw [rows_disjoint_union_left] at df
  have piles : Piles (base ∪ (out ∪ frame)) h (heads s.reg stagedSlots) := by
    rw [eq];exact l.piles.frame (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm sep,df.2⟩)
  have inc : HeapSub e s.heap := by
    intro i r lk;apply st.inc;rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  obtain ⟨t,go,dis,data⟩ := load b l inc
  have all : Piles (base ∪ (out ∪ frame)) s.heap (heads s.reg (temp ++ stagedSlots)) := by
    rw [heads,List.map_append];exact st.append piles
  obtain ⟨dg,rest⟩ := all.above dis
  rw [rows_disjoint_union_right] at dg
  refine ⟨t.mem s.heap,go,⟨t.g ∪ (base ∪ (out ∪ frame)),⟨a.geom,root,loc,base,t.g,out,ads,(Banks.left_reg ..).trans ptr,src,?_,
    rows_disjoint_comm dg.1,?_,rows_disjoint_union_left.mpr ⟨df.1,dg.2⟩,ofr,keys,nd,?_⟩,?_⟩⟩
  · simp only [node,Banks.right_reg];exact data
  · rw [← rows_union_assoc,rows_union_comm dg.1]
  · rw [old,Banks.left_reg];exact pkt
  rw [releaseSlots,heads_left];exact rest

end Pipeline

end DCH.Unified.Merger.MergerInit
