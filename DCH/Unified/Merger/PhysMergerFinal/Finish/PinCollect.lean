module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinFetch
import Mathlib.Tactic

/-! Run the 24 header reads and retain every sampled cache together with its source. -/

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


variable {is : List (Fin 24)}

def Captured (x : Data) (d : Bool) (reg : Slot otherCount) (is : List (Fin 24)) (zs : List SiteData) :=
  (∀ i ∈ is, Collects x d reg i none ∨ ∃ z ∈ zs, Collects x d reg i (some z)) ∧
  ∀ z ∈ zs, ∃ i ∈ is, Collects x d reg i (some z)

def batch : List (Fin 24) → Program otherCount
  | [] => .skip _ _
  | i::is => .seq 0 (fetch i) (batch is)

theorem batch_runs (a : Ready x d m.heap zs) (head : m.reg 4 = front (zs.map SiteData.addr))
    (side : m.reg 5 = bit d) (nil : m.reg 0 = .nil) (nd : is.Nodup) (len : zs.length ≤ is.length) :
    ∃ n, (batch is).Runs m n (901*is.length + 1) m.size ∧ Keep m n is ∧ Captured x d n.reg is zs := by
  induction is generalizing zs m with
  | nil =>
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst zs
    exact ⟨_,(Routine.skip_runs _).mono (by simp) le_rfl,⟨rfl,rfl,rfl,fun _ _ => rfl⟩,
      by simp [Captured]⟩
  | cons i is ih =>
    obtain ⟨y,first,now,next_,one⟩ := fetch_runs i a head side nil
    have next : Ready x d y.heap zs.tail := by
      rw [now.1]
      exact ⟨a.links,by cases zs <;> [exact a.rows;exact a.rows.2],
        fun z mz => a.closed z (List.mem_of_mem_tail mz),fun z mz => a.seed z (List.mem_of_mem_tail mz)⟩
    obtain ⟨n,second,later,rest⟩ := ih next next_ (now.2.2.1.trans side)
      (now.2.1.trans nil) (List.nodup_cons.mp nd).2 (by simp at len ⊢;omega)
    have head' : Collects x d n.reg i zs.head? := by
      apply one.change
      intro k mk
      apply later.2.2.2
      intro j mj m
      exact keys_sep i j (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ mj)) _ mk m
    refine ⟨_,(Routine.seq_runs 0 first second).mono (by simp only [List.length_cons];omega)
      (max_le le_rfl first.output_size),
      ⟨later.1.trans now.1,later.2.1.trans now.2.1,later.2.2.1.trans now.2.2.1,?_⟩,?_,?_⟩
    · intro k off
      exact (later.2.2.2 k (fun j mj => off _ (.tail _ mj))).trans (now.2.2.2 k
        (fun j mj => off j (List.mem_cons.mpr (.inl (List.mem_singleton.mp mj)))))
    · intro j mj
      rcases List.mem_cons.mp mj with rfl|mj
      · cases zs with
        | nil => exact .inl head'
        | cons z zs => exact .inr ⟨z,List.mem_cons_self,head'⟩
      exact (rest.1 _ mj).imp_right fun ⟨z,mz,e⟩ => ⟨_,List.mem_of_mem_tail mz,e⟩
    intro z mz
    cases zs with
    | nil => contradiction
    | cons u zs =>
      rcases List.mem_cons.mp mz with rfl|mz
      · exact ⟨_,List.mem_cons_self,head'⟩
      obtain ⟨j,mj,e⟩ := rest.2 _ mz
      exact ⟨_,.tail _ mj,e⟩

def late : Program otherCount :=
  .seq 0 ((Step.read 5 4 5).toRoutine 0) (batch (List.finRange 24))

theorem late_runs (a : Ready x d m.heap zs) (head : m.reg 4 = front (zs.map SiteData.addr))
    (side : ∃ j, m.reg 5 = .ptr j ∧ Field m.heap j 4 (bit d))
    (nil : m.reg 0 = .nil) (len : zs.length ≤ 24) :
    ∃ r, late.Runs m ⟨r,m.heap⟩ 22000 m.size ∧ Captured x d r (List.finRange 24) zs := by
  obtain ⟨_,addr,_,rd,value⟩ := side
  let y := m.put 5 (bit d)
  have ev : (Step.read 5 4 5).exec m = some y := by simp [Step.exec,addr,rd,value,y]
  obtain ⟨⟨reg,hp⟩,go,keep,got⟩ := batch_runs (m:=y) a (by simp +decide [y,Store.put,head])
    (by simp [y,Store.put]) (by simp +decide [y,Store.put,nil]) (List.nodup_finRange 24) (by simpa using len)
  have same : hp = m.heap := keep.1
  subst hp
  refine ⟨_,(Routine.seq_runs 0 (Step.sound _ 0 ev).1 go).mono ?_ (max_le le_rfl le_rfl),got⟩
  simp [Step.cost]

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
