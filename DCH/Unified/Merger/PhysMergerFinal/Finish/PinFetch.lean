module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBatch
import Mathlib.Tactic

/-! Execute the sample and advance once through the original queue, including short queues. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinUndo
open PinCourse DisjointCoreBack.Hull
open FingerTree24Mut (Step)
open CertRefine.Seed (Contains)
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}


variable {s g : Heap} {east : Bool} {next_ : Word}


variable {m n : Late} {i : Fin 24} {z : SiteData} {b₀ : Bool} {zs : List SiteData}
open TieBookWrapper (bit)
open ArchivePath


def fetch (i : Fin 24) : Program otherCount :=
  .seq 0 (firstStep.toRoutine 0) (.seq 0 (collect true (section_ i)) ((storeNext i).toRoutine 0))

theorem section_off (j : Fin 24) {k : Fin otherCount} (mj : k ∈ section_ j) :
    out k ≠ out (header j) := by
  intro eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mj
  have bad : 24+35*j.val+i.val = j.val := congrArg Fin.val (out_inj eq)
  omega

theorem Gathered.change {W} {r f : Slot W} {ns : List (Fin W)}
    (a : Gathered r ns vs) (keep : ∀ i ∈ ns, f (out i) = r (out i)) :
    Gathered f ns vs := by
  constructor
  · intro j mj;rw [keep _ mj];exact a.1 j mj
  intro v mv
  obtain ⟨j,mj,e⟩ := a.2 v mv
  exact ⟨_,mj,(keep j mj).trans e⟩

theorem Collects.change {r f : Slot otherCount} {t : Option SiteData} (a : Collects x d r i t)
    (keep : ∀ k ∈ keys i, f (out k) = r (out k)) : Collects x d f i t := by
  obtain ⟨w,vs,m,e⟩ := a
  exact ⟨(keep _ List.mem_cons_self).trans w,vs,m.change (fun _ mk => keep _ (.tail _ mk)),e⟩

theorem fetch_runs (i : Fin 24) (a : Ready x d m.heap zs) (head : m.reg 4 = front (zs.map SiteData.addr))
    (side : m.reg 5 = bit d) (nil : m.reg 0 = .nil) :
    ∃ n, (fetch i).Runs m n 900 m.size ∧ Keep m n [i] ∧
      n.reg 4 = front (zs.tail.map SiteData.addr) ∧ Collects x d n.reg i zs.head? := by
  obtain ⟨y,vs,begin_,st,match_,cur,path⟩ := first_run a head side nil
  have zero : y.reg 0 = .nil := (st.2 0 ne01 ne02 ne03).trans nil
  obtain ⟨u,go,keep,got⟩ := collect_runs path zero cur (section_nd i)
  have hp := keep.1.trans st.1
  have small (j : Reg otherCount) (lt : j.val < 16) (a : j ≠ 1) (b : j ≠ 2) (c : j ≠ 3) :
      u.reg j = m.reg j :=
    (keep.2 j a b c (fun i _ => out_off i lt)).trans (st.2 j a b c)
  obtain ⟨n,last,same,next,w,save⟩ := storeNext_runs i (m:=u) (by rw [hp];exact a.rows)
    ((small 4 (by decide) (by decide) (by decide) (by decide)).trans head)
    ((small 0 (by decide) ne01 ne02 ne03).trans nil)
  have prefix_ : (firstStep.toRoutine 0).Runs m y 80 m.size :=
    (Step.sound _ _ begin_).1.mono (by decide) le_rfl
  have end_ : ((storeNext i).toRoutine 0).Runs u n 10 u.size :=
    (Step.sound _ _ last).1.mono (by simp [storeNext,Step.cost]) le_rfl
  have bill : (section_ i).length = 35 := by simp [section_]
  refine ⟨_,(Routine.seq_runs 0 prefix_ (Routine.seq_runs 0 go end_)).mono
    (by rw [bill];decide) (max_le le_rfl ((max_le le_rfl go.output_size).trans prefix_.output_size)),
    ⟨same.trans hp,?_,?_,?_⟩,next,w,vs,got.change ?_,match_⟩
  · exact (save _ (by decide) (out_off _ (by decide))).trans (small _ (by decide) ne01 ne02 ne03)
  · exact (save _ (by decide) (out_off _ (by decide))).trans
      (small _ (by decide) (by decide) (by decide) (by decide))
  · intro k off
    have away := off i List.mem_cons_self
    have ne : out k ≠ out (header i) :=
      fun e => away (List.mem_cons.mpr (.inl (out_inj e)))
    have pos := fun (j : Reg otherCount) (p : j.val < 16) => (out_off k (k:=j) p).symm
    refine (save _ (pos 4 (by decide)) ne).trans ((keep.2 _
      (pos 1 (by decide)) (pos 2 (by decide)) (pos 3 (by decide)) ?_).trans
        (st.2 _ (pos 1 (by decide)) (pos 2 (by decide)) (pos 3 (by decide))))
    exact fun j mj e => away (.tail _ (out_inj e ▸ mj))
  intro k mk
  exact save _ (out_off k (k:=4) (by decide)).symm (section_off _ mk)

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
