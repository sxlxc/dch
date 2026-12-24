module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessSplit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase CertRefine
open TieBookWrapper (Heap Row Split)
open scoped Classical

open PerturbCmp Divide
variable {s : State} {z : SiteData} {f g : Heap} {p q l r : Word} {pivot : Word}
    {xs ys : List TaggedPoint} {lane : List Loc}

structure Prepared (s : State) (f : Heap) (z : SiteData) (l r pivot : Word)
    (xs ys : List TaggedPoint) (lane : List Loc) : Prop where
  owner : z.owner = none
  flags : saved s (arg 4) = {z with closed := false}.flags
  left : Path (f.erase z.addr) true l r xs.reverse
  right : Path (f.erase z.addr) false r l ys
  faces : ∃ v a b, pivot = .ptr v.cache ∧ Facing (f.erase z.addr) true v (some a) ∧
    Facing (f.erase z.addr) false v (some b) ∧ ShadowNeighbors lane v (some b) (some a)

theorem Prepared.bank {u : State} (a : Prepared s f z l r pivot xs ys lane) (eq : saved u = saved s) :
    Prepared u f z l r pivot xs ys lane :=
  ⟨a.owner,by rw [eq,a.flags],a.left,a.right,a.faces⟩

/-- Keep the cache and locator reads that justify the two pending lines. -/
def Faces (h : Heap) (sites : List SiteData) :=
  ∀ a b, sites = [a,b] →
    (∀ d ∈ a.hi.line, Facing h false d.a (some d.b)) ∧
    (∀ d ∈ b.lo.line, Facing h true d.b (some d.a))


/-- Both new descriptors use the pivot and its two immediate neighbors from the
same lane as the splitter payload. -/
def Here (lane : List Loc) (e : BoundRec) :=
  e.vertex ∈ lane ∧ ∀ l ∈ e.line, l.a ∈ lane ∧ l.b ∈ lane

def Origins (lane : List Loc) (sites : List SiteData) :=
  ∀ a b, sites = [a,b] → Here lane a.hi ∧ Here lane b.lo

theorem from_neighbors {v a b : Loc} (adj : ShadowNeighbors lane v (some b) (some a)) :
    v ∈ lane ∧ a ∈ lane ∧ b ∈ lane := by
  obtain ⟨i,hi,rfl,ne,pr⟩ := adj
  exact ⟨List.getElem_mem _,List.mem_of_mem_take (List.mem_of_getLast? pr),
    List.mem_of_getElem? ne⟩

theorem spawn_runs {i u v : ℕ} {h₁ h₂ : Heap}
    (ptr : saved s anchor = .ptr z.addr) (part : Split s.heap g f)
    (head : f.lookup z.addr = some (siteRow z p q l r))
    (data : Prepared s f z l r ((low s).reg 3) xs ys lane) :
    let a := takeSite z i h₁ u ((low s).reg 0)
    let b := dropSite z i h₂ v ((low s).reg 7)
    ∃ t x y, spawn.Runs s t 117 (s.size+5) ∧ saved t = saved s ∧
      Children s t z a b x y l r ∧
      sliceLen t.heap (true,x) + sliceLen t.heap (false,y) = (xs ++ ys).length ∧
      archiveReserve [x,y] = archiveReserve [a,b] ∧ Faces (f.erase z.addr) [x,y] ∧ Origins lane [x,y] := by
  intro a b
  obtain ⟨j,one,jd⟩ := transfer_runs ptr ((swapSplit part).read head)
  have inc : Seed.Contains (f.erase z.addr) j.heap := by
    rw [jd.heap]
    exact fun _ _ lk => ((swapSplit part).erase (Finmap.mem_of_lookup_eq_some head)).read lk
  obtain ⟨w,prev,next,eq,left,right,adj⟩ := data.faces
  have lport : Ports (low j) true a :=
    ⟨jd.lo,jd.keep 0 (by decide),jd.flag.trans data.flags⟩
  have rport : Ports (low j) false b :=
    ⟨jd.hi,jd.keep 7 (by decide),jd.flag.trans data.flags⟩
  obtain ⟨t,k,i₁,i₂,i₃,i₄,i₅,i₆,two,save,pr,pl,out,link,last,len,res⟩ :=
    Access.splitChildren_runs lport rport ((jd.keep 3 (by decide)).trans eq)
      (left.mono inc) (right.mono inc)
      (xs:=xs) (ys:=ys) (by rw [jd.first,jd.last];exact Scan.path_mono data.left inc)
      (by rw [jd.last,jd.first];exact Scan.path_mono data.right inc)
  refine ⟨t,_,_,(Routine.seq_runs (port 27) one two).mono le_rfl (by have := jd.size;omega),
    save.trans jd.bank,⟨⟨j,k,i₁,i₂,i₃,i₄,i₅,i₆,prev,next,w,jd,eq,pr,pl,rfl,rfl⟩,
      out,link,last.trans jd.work⟩,len,res,?_,?_⟩
  · intro first second same
    obtain ⟨rfl,rfl⟩ := List.cons.inj same |>.imp_right (fun e => (List.cons.inj e).1)
    constructor
    · intro d m
      cases Option.some.inj m
      exact right
    intro d m
    cases Option.some.inj m
    exact left
  intro first second same
  obtain ⟨rfl,rfl⟩ := List.cons.inj same |>.imp_right (fun e => (List.cons.inj e).1)
  obtain ⟨mw,mp,mn⟩ := from_neighbors adj
  refine ⟨⟨mw,?_⟩,mw,?_⟩
  · intro d m
    cases Option.some.inj m
    exact ⟨mw,mn⟩
  intro d m
  cases Option.some.inj m
  exact ⟨mp,mw⟩

end DCH.Unified.Merger.TwoPhaseEngine.Access
