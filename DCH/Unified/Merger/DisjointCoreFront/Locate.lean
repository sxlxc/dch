module
public import DCH.Unified.Merger.DisjointCoreFront.Candidates
public import DCH.Unified.Merger.DisjointCoreFront.Retire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

def locateNeighborhood : Routine R_front 10 := (readNeighborhood.toRoutine 8).bank spare

def IndexedAt (x : Data) (v : Loc) (w : Word) :=
  (w = .nil ∧ (x.Unanchored ∨ ∀ z ∈ x.both, ¬covers z v)) ∨
    ∃ z ∈ x.both, w = .ptr z.addr ∧ v.incident = some z.addr ∧
      (z.lo.vertex.addr = v.addr ∨ z.hi.vertex.addr = v.addr ∨ v ∈ z.inner)

variable {d : Directory} {I J : Inputs} {K G : Finset Point} {u : Point → ℕ} {b low : Bool}
  {p : Point} {xs : List Point} {r k : ℕ} {h f : Heap} {x : Data}

theorem indexed_at (g : Graph x r h) (l : Logical x I K u) {v : Loc}
    (m : v ∈ x.all) {w : Word} (ptr : w = optPtr v.incident) : IndexedAt x v w := by
  cases eq : v.incident with
  | none =>
    refine .inl ⟨by rw [ptr,eq];rfl,?_⟩
    obtain ⟨_,cert⟩ := l.cert.exists
    rcases cert.incidence with full | empty
    · refine .inr (fun z n c => ?_)
      have has := (incident_iff g full m).mpr ⟨z,n,c⟩
      simp [eq] at has
    exact .inl empty
  | some j =>
    obtain ⟨z,n,rfl,hit⟩ := g.incident v m j eq
    exact .inr ⟨z,n,by rw [ptr,eq];rfl,eq,hit⟩

/-- The old graph and its certified archive determine the pivot neighborhood
before the front routine reads any rows. -/
theorem core_neighbors (rep : CoreRep d r I K u k h)
    (edit : PerturbedEdit I K b p xs J G low) :
    ∃ x j tab a v w, LiveGraph x r j h tab ∧ Logical x I K u ∧ Bases d I x h ∧
      k = charge I x ∧ a.pivot.addr = u p ∧ Located x b a ∧ Readable j a ∧
      a.pivot.point = real K b p ∧ Neighbors x b a v w := by
  obtain ⟨x,j,tab,live,l,base,cost⟩ := rep.layout
  have g := live.graph
  have dir : Bases d I x j := ⟨fun q m n => base.outside q m
    (Finmap.mem_keys.mpr (live.placed.old (Finmap.mem_keys.mp n))),base.inj,base.realBase⟩
  obtain ⟨a,pos,rd,eq,pt,_⟩ := locate_pivot g l dir edit.pivot.1 edit.pivot.2.1
  obtain ⟨v,w,n⟩ := locate_neighbors l pos edit pt
  exact ⟨x,j,tab,a,v,w,live,l,base,cost,eq,pos,rd,pt,n⟩

/-- Both physical edit modes supply a real pivot with two immediate
source neighbors. The three shortcut candidates are read before retirement. -/
theorem locateNeighborhood_runs {s : Store R_front 10} (rep : CoreRep d r I K u k h)
    (edit : PerturbedEdit I K b p xs J G low) (part : Split s.heap h f)
    (cur : (wide s).reg 0 = .ptr (u p)) :
    ∃ t x a v w baseHeap tab, locateNeighborhood.Runs s t 25 s.size ∧ t.heap = s.heap ∧
      (wide t).reg 0 = (wide s).reg 0 ∧ (wide t).reg 1 = (wide s).reg 1 ∧
      (wide t).reg 9 = (wide s).reg 9 ∧ LiveGraph x r baseHeap h tab ∧ Logical x I K u ∧
      Bases d I x h ∧ k = charge I x ∧ a.pivot.addr = u p ∧ Located x b a ∧
      Readable baseHeap a ∧ Neighbors x b a v w ∧ Neighborhood x v w a (wide t) ∧
      IndexedAt x v ((wide t).reg 4) ∧ IndexedAt x a.pivot ((wide t).reg 5) ∧
      IndexedAt x w ((wide t).reg 6) := by
  obtain ⟨x,j,tab,a,v,w,live,l,base,cost,eq,pos,rd,_,n⟩ := core_neighbors rep edit
  have g := live.graph
  obtain ⟨t,go,hp,zero,one,nine,found⟩ := readNeighborhood_runs (s:=wide s) live part rd
    (by rw [eq];exact cur) n
  let ext := s.extra (R:=35) (K:=spare)
  have run := (readNeighborhood.toRoutine 8).bank_runs ext go
  rw [show (wide s).extend ext = s from Store.extend_base _] at run
  refine ⟨_,x,a,v,w,j,tab,run,hp,?_⟩
  rw [show wide (t.extend ext) = t from Store.base_extend ..]
  obtain ⟨_,_,e⟩ := n.span
  have mem {y : Loc} (m : y = v ∨ y = a.pivot ∨ y = w) : y ∈ x.all := by
    apply inAll (b:=b)
    rcases m with rfl|rfl|rfl <;> simp [e]
  exact ⟨zero,one,nine,live,l,base,cost,eq,pos,rd,n,found,
    indexed_at g l (mem (.inl rfl)) found.westSite,
    indexed_at g l (mem (.inr (.inl rfl))) found.centerSite,
    indexed_at g l (mem (.inr (.inr rfl))) found.eastSite⟩

end DCH.Unified.Merger.DisjointCoreFront
