module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SplitPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp
namespace Divide
variable {s : State} {z : SiteData} {f g : Heap} {p q l r : Word} {pivot : Word}
    {xs ys : List TaggedPoint}

structure Ready (s : State) (f : Heap) (z : SiteData) (l r pivot : Word)
    (xs ys : List TaggedPoint) : Prop where
  owner : z.owner = none
  flags : saved s (arg 4) = {z with closed := false}.flags
  left : Path (f.erase z.addr) true l r xs.reverse
  right : Path (f.erase z.addr) false r l ys
  faces : ∃ v a b, pivot = .ptr v.cache ∧ Shadow.Facing (f.erase z.addr) true v (some a) ∧
    Shadow.Facing (f.erase z.addr) false v (some b)

theorem Ready.bank {u : State} (a : Ready s f z l r pivot xs ys) (eq : saved u = saved s) :
    Ready u f z l r pivot xs ys :=
  ⟨a.owner,by rw [eq,a.flags],a.left,a.right,a.faces⟩

def spawn : Machine := .seq (port 27) transfer splitChildren

structure Children (s t : State) (z a b x y : SiteData) (l r : Word) : Prop where
  created : ∃ u v i j k m n o prev next w,
    Staged s u z l r ∧ (low s).reg 3 = .ptr w.cache ∧
    Built (low u) v false b w prev i j k ∧ Built v (low t) true a w next m n o ∧
    x = child true a (pending true w next m n) o ∧
    y = child false b (pending false w prev i j) k
  head : (low t).reg 26 = .ptr x.addr
  link : field t.heap x.addr 9 = .ptr y.addr
  tail : field t.heap y.addr 9 = saved s (arg 8)

theorem spawn_runs {i u v : ℕ} {h₁ h₂ : Heap}
    (ptr : saved s anchor = .ptr z.addr) (part : Split s.heap g f)
    (head : f.lookup z.addr = some (siteRow z p q l r))
    (data : Ready s f z l r ((low s).reg 3) xs ys) :
    let a := takeSite z i h₁ u ((low s).reg 0)
    let b := dropSite z i h₂ v ((low s).reg 7)
    ∃ t x y, spawn.Runs s t 117 (s.size+5) ∧ saved t = saved s ∧
      Children s t z a b x y l r ∧
      sliceLen t.heap (true,x) + sliceLen t.heap (false,y) = (xs ++ ys).length ∧
      archiveReserve [x,y] = archiveReserve [a,b] := by
  intro a b
  obtain ⟨j,one,jd⟩ := transfer_runs ptr ((swapSplit part).read head)
  have inc : Seed.Contains (f.erase z.addr) j.heap := by
    rw [jd.heap]
    exact fun _ _ lk => ((swapSplit part).erase (Finmap.mem_of_lookup_eq_some head)).read lk
  obtain ⟨w,prev,next,eq,left,right⟩ := data.faces
  have lport : Ports (low j) true a :=
    ⟨jd.lo,jd.keep 0 (by decide),jd.flag.trans data.flags⟩
  have rport : Ports (low j) false b :=
    ⟨jd.hi,jd.keep 7 (by decide),jd.flag.trans data.flags⟩
  obtain ⟨t,k,i₁,i₂,i₃,i₄,i₅,i₆,two,save,pr,pl,out,link,last,len,res⟩ :=
    splitChildren_runs lport rport ((jd.keep 3 (by decide)).trans eq)
      (face_mono left inc) (face_mono right inc)
      (xs:=xs) (ys:=ys) (by rw [jd.first,jd.last];exact Scan.path_mono data.left inc)
      (by rw [jd.last,jd.first];exact Scan.path_mono data.right inc)
  exact ⟨t,_,_,(Routine.seq_runs (port 27) one two).mono le_rfl (by have := jd.size;omega),
    save.trans jd.bank,⟨⟨j,k,i₁,i₂,i₃,i₄,i₅,i₆,prev,next,w,jd,eq,pr,pl,rfl,rfl⟩,
      out,link,last.trans jd.work⟩,len,res⟩

end Divide

end DCH.Unified.Merger.DisjointCoreTwoPhase
