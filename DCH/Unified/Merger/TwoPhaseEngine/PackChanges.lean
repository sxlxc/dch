module
public import DCH.Unified.Merger.TwoPhaseEngine.PackDirection
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Second.Direction
open Fusion Pinned ArchiveWindow
open FingerTree24Mut (Step)
variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {blocks old : List (HeldSegment S D tab)} {x : Data} {side : Bool} {τ : Params}
    {d f h base : Heap} {s t : State} {bs : List (SiteBand S T H)}
    {w : Word} {zs prior : List SiteData}

def bitOf (bs : List (SiteBand S T H)) (d : Bool) := first (sweep bs none []) d

theorem retain {p : Word} {z : SiteData}
    (cur : saved s (arg 3) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (row : s.heap.lookup z.addr = some (siteRow z p w)) (data : Payload f z)
    (sub : Seed.Contains f s.heap) (fresh : z.addr ∉ f)
    (ret : Retained base .nil f (saved s (cell 31)) prior) :
    ∃ v, body.Runs s v 96 s.size ∧ v.heap = s.heap.insert z.addr (siteRow z p (saved s (cell 31))) ∧
      saved v (arg 3) = w ∧ saved v (cell 31) = .ptr z.addr ∧ saved v (arg 9) = .nil ∧
      saved v (cell 25) = saved s (cell 25) ∧ Keeps s v ∧ bit v = false := by
  obtain ⟨t,go,_,hp,more,ptr,bank⟩ := retain_runs
    ((keep s _ (by decide) (by decide)).trans cur) ((keep s _ (by decide) (by decide)).trans zero)
    row data sub
  have ne : saved t (cell 31) ≠ saved s (cell 31) := by
    rw [ptr]
    generalize eq : saved s (cell 31) = value at ret ⊢
    cases ret with
    | nil => simp
    | cons =>
      intro h
      exact fresh (Finmap.mem_insert.mpr (.inl (Word.ptr.inj h)))
  obtain ⟨v,run,eq,fixed,dir⟩ := wrap go (fun i hi => bank _ (fun e => by
    have : i.val = 3 := congrArg Fin.val e;omega) (fun e => by
    have : i.val = 31 := congrArg Fin.val e;omega))
  rw [keep _ _ (by decide) (by decide)] at hp
  refine ⟨v,run,eq.trans hp,(fixed _ (by decide)).trans more,(fixed _ (by decide)).trans ptr,
    (fixed _ (by decide)).trans ((bank _ (by decide) (by decide)).trans
      ((keep _ _ (by decide) (by decide)).trans zero)),
    (fixed _ (by decide)).trans ((bank _ (by decide) (by decide)).trans
      (keep _ _ (by decide) (by decide))),?_,dir.trans (ite_eq_right ne)⟩
  rintro i (rfl|rfl|rfl) <;> exact (fixed _ (by decide)).trans
    ((bank _ (by decide) (by decide)).trans (keep _ _ (by decide) (by decide)))

theorem batch {g : Heap} {v : Word} {out : Option (EdgeEquality S T H × EdgeEquality S T H × BandJob)}
    (rows : ReverseBatch h v bs g w out) (hp : Split s.heap h d)
    (cur : saved s (arg 3) = v) (zero : saved s (arg 9) = .nil)
    (tape : Tape base x side τ d (saved s (cell 25)) old) :
    v ≠ .nil ∧ ∃ a, body.Runs s a (384*bs.length+8) s.size ∧
      a.heap = packedHeap (g ∪ d) w (saved s (cell 25)) (jobOf out) ∧
      saved a (arg 3) = w ∧ saved a (cell 25) = packedHead (saved s (cell 25)) (jobOf out) ∧
      saved a (arg 9) = .nil ∧ saved a (cell 31) = saved s (cell 31) ∧
      Keeps s a ∧ bit a = if out.isSome then true else bit s := by
  obtain ⟨batch,_⟩ := rows.frame hp.sep
  obtain ⟨live,t,go,eq,ptr,head,bank⟩ := batch.run (s:=start s) hp.eq
    ((keep s _ (by decide) (by decide)).trans cur) ((keep s _ (by decide) (by decide)).trans zero)
  obtain ⟨a,run,ha,keep',flag⟩ := wrap go (fun i hi => bank _ (fun e => by
    have : i.val = 3 := congrArg Fin.val e;omega) (fun e => by
    have : i.val = 25 := congrArg Fin.val e;omega) (fun e => by
    have : i.val = 7 := congrArg Fin.val e;omega))
  rw [keep _ _ (by decide) (by decide)] at eq head
  have same := (bank (cell 31) (by decide) (by decide) (by decide)).trans
    (keep s _ (by decide) (by decide))
  refine ⟨live,a,run,ha.trans eq,(keep' _ (by decide)).trans ptr,(keep' _ (by decide)).trans head,
    (keep' _ (by decide)).trans ((bank _ (by decide) (by decide) (by decide)).trans
      ((keep _ _ (by decide) (by decide)).trans zero)),(keep' _ (by decide)).trans same,?_,?_⟩
  · rintro i (rfl|rfl|rfl) <;> exact (keep' _ (by decide)).trans
      ((bank _ (by decide) (by decide) (by decide)).trans (keep _ _ (by decide) (by decide)))
  rw [flag,ite_eq_left same,head]
  rcases out with _|⟨e,r,j⟩
  · exact ite_eq_left rfl
  apply ite_eq_right
  change Word.ptr j.addr ≠ _
  have off := hp.sep _ (rows.bounds.2.1 j rfl).1
  generalize hv : saved s (cell 25) = value at tape ⊢
  cases tape with
  | nil => simp
  | cons =>
    intro h
    exact off (Finmap.mem_insert.mpr (.inl (Word.ptr.inj h)))

end Second.Direction

end DCH.Unified.Merger.TwoPhaseEngine
