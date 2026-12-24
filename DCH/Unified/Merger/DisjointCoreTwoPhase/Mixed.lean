module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Retain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open DCH.Unified.JoinDelete
open scoped Classical

/-- Joined wrappers borrow the facing lines and incident links. Empty and
single splitters keep their storage in the frame. -/
inductive Mixed (f : Heap) :
    Heap → Word → List SiteData → List SiteData → List SiteData → Prop
  | nil : Mixed f f .nil [] [] []
  | pass {h w p zs jobs kept z} (tail : Mixed f h w zs jobs kept)
      (payload : Payload f z) (fresh : z.addr ∉ h) :
      Mixed f (h.insert z.addr (siteRow z p w)) (.ptr z.addr) (z::zs) jobs (z::kept)
  | join {h w p zs jobs kept} {z : SiteData} {r : ReverseSpan}
      {c : ProtectedColoring z.entries.length}
      (tail : Mixed f h w zs jobs kept)
      (tree : SplitterFast.Wrapped true SplitterFast.JoinedRep z.handle z.entries c z.splitterPhi z.storage)
      (len : z.keys.length = z.inner.length) (sorted : (Candidate.keys r.vs).Pairwise (· < ·))
      (path : Candidate.Segment f r.stop r.first r.vs.reverse)
      (sep : z.storage.Disjoint h) (fresh : z.addr ∉ z.storage ∪ h)
      (src : SpanSource f z r) :
      Mixed f ((z.storage ∪ h).insert z.addr (siteRow z p w)) (.ptr z.addr) (z::zs) (z::jobs) kept

variable {f h : Heap} {w : Word} {zs jobs kept : List SiteData}

theorem JoinedList.mixed (rows : JoinedList f h w zs) : Mixed f h w zs zs [] := by
  induction rows with
  | nil => exact .nil
  | cons _ tree len sorted path sep fresh aux ih => exact .join ih tree len sorted path sep fresh aux

theorem Mixed.contains (rows : Mixed f h w zs jobs kept) : Seed.Contains f h := by
  induction rows with
  | nil => exact fun _ _ lk => lk
  | pass _ _ fresh ih => exact fun _ _ lk => Divide.include_insert fresh _ _ _ (ih _ _ lk)
  | join _ _ _ _ _ sep fresh _ ih =>
    exact fun _ _ lk => Divide.include_insert fresh _ _ _ (TieBookWrapper.rightRead sep (ih _ _ lk))

theorem Mixed.reserve (rows : Mixed f h w zs jobs kept) :
    archiveReserve zs = archiveReserve jobs + archiveReserve kept ∧
    zs.length = jobs.length + kept.length := by
  induction rows with
  | nil => exact ⟨rfl,rfl⟩
  | pass | join =>
    simp only [show ∀ (z : SiteData) xs, archiveReserve (z::xs) = siteReserve z + archiveReserve xs
      from fun _ _ => rfl,List.length_cons]
    omega

theorem Mixed.insert (rows : Mixed f h w zs jobs kept) {k : ℕ} (off : k ∉ h) (v : TieBookWrapper.Row) :
    Mixed (f.insert k v) (h.insert k v) w zs jobs kept := by
  have sub : Seed.Contains f (f.insert k v) := Divide.include_insert (fun m => by
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
    exact off (Finmap.mem_of_lookup_eq_some (rows.contains _ _ lk))) _
  induction rows with
  | nil => exact .nil
  | @pass h w p zs jobs kept z _ data fresh ih =>
    rw [Finmap.mem_insert,not_or] at off
    rw [Finmap.insert_insert_of_ne _ (Ne.symm off.1)]
    exact .pass (ih off.2) ⟨data.low.mono sub,data.high.mono sub,
      fun _ _ lk => sub _ _ (data.sub _ _ lk),data.closed,data.tree⟩
      (fun m => (Finmap.mem_insert.mp m).elim (Ne.symm off.1) fresh)
  | @join h w p zs jobs kept z r c _ tree len sorted path sep fresh src ih =>
    simp only [Finmap.mem_insert,Finmap.mem_union,not_or] at off
    obtain ⟨kz,kt,kh⟩ := off
    rw [Finmap.insert_insert_of_ne _ (Ne.symm kz),rows_union_comm sep,Finmap.insert_union,
      rows_union_comm (rows_disjoint_insert_left (rows_disjoint_comm sep) kt)]
    refine .join (ih kh) tree len sorted (path.mono sub)
      (rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm sep) kt)) ?_ (src.mono sub)
    simp only [Finmap.mem_union,Finmap.mem_insert] at fresh ⊢
    exact fun m => fresh (m.imp_right fun v => v.resolve_left (Ne.symm kz))

/-- The retained chain owns exactly the relocated headers above f. -/
inductive Retained (f : Heap) (start : Word) : Heap → Word → List SiteData → Prop
  | nil : Retained f start f start []
  | cons {g u xs z p} (tail : Retained f start g u xs) (data : Payload g z) (fresh : z.addr ∉ g) :
      Retained f start (g.insert z.addr (siteRow z p u)) (.ptr z.addr) (z::xs)

theorem Retained.rows (out : Retained f .nil h w zs) :
    Seed.Contains f h ∧ w = front (zs.map SiteData.addr) ∧ ∀ z ∈ zs, Clean h z := by
  induction out with
  | nil => exact ⟨fun _ _ lk => lk,rfl,by simp⟩
  | @cons g u xs z p _ data fresh ih =>
    have inc := Divide.include_insert fresh (siteRow z p u)
    refine ⟨fun _ _ lk => inc _ _ (ih.1 _ _ lk),rfl,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact data.clean fresh
    exact (ih.2.2 _ m).mono inc

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
