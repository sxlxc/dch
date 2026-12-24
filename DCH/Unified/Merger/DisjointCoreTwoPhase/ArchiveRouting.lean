module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalChain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

open SplitterFast (fastSplitter Wrapped Single JoinedRep)

variable {s u : State} {z : SiteData} {f h : Heap} {w a : Word}
    {xs jobs kept : List SiteData} {b : Phase.Queue}

def Fusion.NeedsJoin (z : SiteData) :=
  ∃ c, Wrapped true JoinedRep z.handle z.entries c z.splitterPhi z.storage

theorem Clean.routing (row : Clean h z) : Payload h z ∨ NeedsJoin z := by
  obtain ⟨closed,c,tree⟩ := row.suspended
  have data : z.handle = .nil ∨ Wrapped false Single z.handle z.entries c z.splitterPhi z.storage →
      Payload h z := fun tag => ⟨⟨row.low,fun l m => row.lines l (.inl m)⟩,
    ⟨row.high,fun l m => row.lines l (.inr m)⟩,row.tree,closed,c,tree,tag⟩
  rcases tree with ⟨nil,_⟩|⟨_,flag,rep⟩
  · exact .inl (data (.inl nil))
  cases flag
  · exact .inl (data (.inr rep))
  exact .inr ⟨c,rep⟩

theorem Fusion.Payload.skip (data : Payload h z) : ¬ NeedsJoin z := by
  obtain ⟨tag,read,ne⟩ := data.tag (fun _ _ lk => lk)
  rintro ⟨_,v,_,⟨i,ptr,_,eq⟩,_⟩
  have lk : z.storage.lookup i = some (SplitterFast.snap v true) := by
    rw [eq];exact Finmap.lookup_insert _
  rcases read with ⟨nil,_⟩|⟨j,r,pos,other,rfl⟩
  · rw [ptr] at nil;cases nil
  obtain rfl := Word.ptr.inj (ptr.symm.trans pos)
  obtain rfl := Option.some.inj (other.symm.trans (data.sub _ _ lk))
  exact ne rfl

theorem Fusion.Mixed.routes (rows : Mixed f h w xs jobs kept) :
    jobs = xs.filter (fun z => decide (NeedsJoin z)) ∧
    kept = xs.filter (fun z => !decide (NeedsJoin z)) := by
  induction rows with
  | nil => simp
  | pass _ data _ ih => simp [data.skip,ih.1,ih.2]
  | @join _ _ _ _ _ _ z _ c _ tree _ _ _ _ _ _ ih =>
    have tag : NeedsJoin z := ⟨c,tree⟩
    simp [tag,ih.1,ih.2]

def Archive.Links (h : Heap) : List SiteData → Prop
  | [] => True
  | z::xs => (∃ p, h.lookup z.addr = some (siteRow z p (front (xs.map SiteData.addr)))) ∧ Links h xs

theorem Archive.Links.retained (chain : Links h xs)
    (ready : ∀ z ∈ xs, Clean h z) (unjoined : ∀ z ∈ xs, ¬ NeedsJoin z) :
    Phase.Linked h xs := by
  induction xs with
  | nil => exact .nil
  | cons z xs ih =>
    obtain ⟨⟨_,row⟩,tail⟩ := chain
    exact .cons row ((ready z List.mem_cons_self).routing.resolve_right (unjoined z List.mem_cons_self))
      (ih tail (fun _ m => ready _ (.tail _ m)) (fun _ m => unjoined _ (.tail _ m)))

theorem packAll_unjoined (chain : Archive.Links s.heap b.done)
    (clean : ∀ z ∈ b.done, Clean s.heap z) (unjoined : ∀ z ∈ b.done, ¬ NeedsJoin z)
    (nd : (b.done.flatMap SiteData.ids).Nodup)
    (cursor : saved s (arg 3) = front (b.done.map SiteData.addr))
    (zero : saved s (arg 9) = .nil)
    (start : saved s (cell 31) = .nil) :
    ∃ t, packAllRoutine.Runs s t (110*b.done.length+3) s.size ∧ t.size = s.size ∧
      saved t (cell 25) = .nil ∧ saved t (cell 31) = front (b.done.reverse.map SiteData.addr) ∧
      ∀ z ∈ b.done, Clean t.heap z := by
  obtain ⟨f,rows,_⟩ := (chain.retained clean unjoined).layout nd
  rw [← cursor] at rows
  obtain ⟨t,js,g,go,sz,tape,ret,rep,_⟩ := packAll_handles_all rows zero start
  have eq : js = [] := List.length_eq_zero_iff.mp rep.length_eq.symm
  subst js
  obtain ⟨d,ds,part⟩ := tape.rows
  generalize pos : saved t (cell 25) = p at ds
  cases ds
  have hp : t.heap = g := by rw [part.eq,Finmap.empty_union]
  exact ⟨t,go,sz,pos,ret.rows.2.1,fun z m => hp.symm ▸ ret.rows.2.2 z (List.mem_reverse.mpr m)⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
