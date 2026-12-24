module
public import DCH.Unified.Merger.DisjointCoreWindow.IndexRoute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace Scrubbing
open ArchivePath

def hitPtr (x : Data) (tab : IncidentTable) (b : BoundRec) :=
  optPtr ((b.line.bind Line.hitA).bind fun v => if v ∈ x.all then some (tab v).addr else none)

def hitCut (b : BoundRec) := optPtr (b.line.bind Line.route)

def field (high : Bool) : Fin 10 := if high then 3 else 2

structure Traced (x : Data) (tab : IncidentTable) (k : Heap) (z : SiteData) (high : Bool) : Prop where
  origin : Trace k (tag x tab) (.ptr z.addr) [field high,1,6,6] false
    (.ptr (tab (z.endAt high).vertex).addr)
  segment : Trace k (tag x tab) (.ptr z.addr) [field high,2,2,6,6] false
    (hitPtr x tab (z.endAt high))
  shortcut : Trace k (tag x tab) (.ptr z.addr) [field high,2,4] true
    (hitCut (z.endAt high))

variable {x : Data} {r : ℕ} {h g k : Heap} {a tab : IncidentTable} {dead : Finset ℕ}
  {z : SiteData} {s : Store R_win 10} {kind : KindAt} {dest : Targets}
  {p : Port} {q : Job} {w u : Word} {js : List (Fin 10)}

theorem trace_end (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : z ∈ x.both) (high : Bool) : Traced x tab k z high := by
  let b := z.endAt high
  have e : b ∈ [z.lo,z.hi] := by cases high <;> simp [b,SiteData.endAt]
  obtain ⟨row,rd,lo,hi⟩ := header_after live log m
  have off := tag_site live log (i:=z.addr) (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩)
  have first : row (field high) = .ptr b.addr := by cases high <;> assumption
  obtain ⟨mv,lk,bk,lines⟩ := bound_after live log m e
  refine ⟨Trace.hop rd off first (Trace.hop lk bk rfl (from_cache live log mv).1),?_,?_⟩
  · apply Trace.hop rd off first
    apply Trace.hop lk bk (show boundRow b .nil 2 = optPtr (b.line.map Line.addr) from rfl)
    change Trace _ _ _ _ _ (hitPtr x tab b)
    unfold hitPtr
    cases el : b.line with
    | none => exact Trace.empty
    | some l =>
      obtain ⟨read,lk',verts⟩ := lines l el
      apply Trace.hop read lk' (show lineRow l 2 = optPtr (l.hitA.map Loc.cache) from rfl)
      rw [Option.bind_some]
      cases ev : l.hitA with
      | none => exact Trace.empty
      | some v =>
        rw [Option.bind_some]
        by_cases mv : v ∈ x.all
        · rw [ite_eq_left mv];exact (from_cache live log mv).1
        rw [ite_eq_right mv]
        obtain ⟨c,mc,p⟩ := (verts.point _ ev).resolve_left mv
        obtain ⟨d,n⟩ : ∃ d, c ∈ x.cuts d :=
          (List.mem_append.mp mc).elim (fun q => ⟨false,q⟩) (fun q => ⟨true,q⟩)
        obtain ⟨lk,off⟩ := point_after live log n p
        exact Trace.hop lk off (show cutPointRow v.point 6 = .nil from rfl) Trace.empty
  apply Trace.hop rd off first
  apply Trace.hop lk bk (show boundRow b .nil 2 = optPtr (b.line.map Line.addr) from rfl)
  change Trace _ _ _ _ _ (hitCut b)
  unfold hitCut
  cases el : b.line with
  | none => exact Trace.empty
  | some l =>
    obtain ⟨read,lk',verts⟩ := lines l el
    apply Trace.hop read lk' (show lineRow l 4 = optPtr l.route from rfl)
    rw [Option.bind_some]
    refine ⟨.done _,?_⟩
    rcases verts with ⟨eq,_⟩|⟨c,mc,eq,_⟩
    · rw [eq];exact .inl rfl
    obtain ⟨d,n⟩ : ∃ d, c ∈ x.cuts d :=
      (List.mem_append.mp mc).elim (fun q => ⟨false,q⟩) (fun q => ⟨true,q⟩)
    obtain ⟨_,_,lk⟩ := cut_after live log n
    rw [eq]
    exact .inr ⟨_,Finmap.mem_of_lookup_eq_some lk,rfl,by simp [tag,inCuts n]⟩

theorem Route.unique (one : Route k kind .nil u js w)
    {y : Word} (two : Route k kind .nil u js y) : w = y := by
  induction one generalizing y with
  | done => cases two <;> rfl
  | nil => cases two <;> rfl
  | stop => cases two <;> rfl
  | hop _ _ lk _ ih =>
    cases two with
    | hop _ _ rd rest =>
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      exact ih rest

theorem trace_visit (nil : (windowBank s).reg 4 = .nil)
    (paths : ∀ j ∈ jobs, Ready (windowBank s) k kind dest j)
    (m : q ∈ jobs) (start : (windowBank s).reg q.port = u)
    (trace : Trace k kind u q.path q.cut w) : w ∈ jobs.map dest := by
  have path := (paths _ m).path
  rw [nil,start] at path
  exact List.mem_map.mpr ⟨q,m,path.unique trace.path⟩

end Scrubbing

end DCH.Unified.Merger.DisjointCoreWindow
