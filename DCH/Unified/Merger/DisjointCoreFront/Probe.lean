module
public import DCH.Unified.Merger.DisjointCoreFront.ShadowFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore CertRefine
open DCH.Unified.JoinDelete (optPtr)
open TieBookWrapper (Heap Split)
open SplitterFast (fastSplitter)
open Shadow (lineWord)
open scoped Classical

variable {x : Data} {b : Bool} {r : ℕ} {h f : Heap} {z : SiteData}

def shadowOracle := Routine.seq (Color.port 0) (Shadow.runBit false 4 2) (Shadow.runBit true 5 3)

theorem site_oracle {tab : IncidentTable} {c : ProtectedColoring z.entries.length} (graph : Graph x r h)
    (checks : inspects (x.lane b) z c)
    (cache : ∀ v ∈ x.all, f.lookup v.cache = some (cached v))
    (loc : ∀ v ∈ x.all, ∀ row, h.lookup v.addr = some row → f.lookup v.addr = some (pinned row (tab v)))
    (lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line →
        l.a ∈ x.all ∧ l.b ∈ x.all ∧ f.lookup l.addr = some (lineRow l) ∧
        (∀ v ∈ l.hitA, SymbolicCreate.TaggedPointRow f v.cache v.point) ∧ (∀ v ∈ l.hitB, SymbolicCreate.TaggedPointRow f v.cache v.point)) :
    SplitterIO.Oracle shadowOracle coreOracleCost f (lineWord (facingLine z.lo))
      (lineWord (facingLine z.hi)) z.entries c := by
  intro i s a inc left right ptr pay
  obtain ⟨v,n,p,key,adj,bits⟩ := checks i
  rw [key] at pay
  have cs (w) (m : w ∈ x.all) := inc _ _ (cache w m)
  have ls := stored_reads (z:=z) cs (fun l e => by
    obtain ⟨u,w,lk,d⟩ := lines l e
    have lift_ (v : Loc) (a : SymbolicCreate.TaggedPointRow f v.cache v.point) :
        SymbolicCreate.TaggedPointRow s.heap v.cache v.point := by
      obtain ⟨_,rd,p⟩ := a
      exact ⟨_,inc _ _ rd,p⟩
    exact ⟨u,w,inc _ _ lk,fun _ n => lift_ _ (d.1 _ n),fun _ n => lift_ _ (d.2 _ n)⟩)
  obtain ⟨red,blue⟩ := facing_reads (tab:=tab) graph cs (fun w m _ lk => inc _ _ (loc w m _ lk)) adj
  obtain ⟨u,go,hu,rb,keep⟩ := Shadow.runBit_runs 2 ptr pay red left (fun l e => ls l (.inl e))
  obtain ⟨t,run,ht,bb,kept⟩ := Shadow.runBit_runs 3 ((keep 1 (by decide)).trans ptr)
    (v:=v) (high:=true) (n:=p) (by rwa [hu]) (by rwa [hu])
    ((keep 5 (by decide)).trans right) (fun l e => by rw [hu];exact ls l (.inr e))
  have sz : u.size = s.size := congrArg (fun g : Rows 10 => g.keys.card) hu
  rw [bits]
  exact ⟨t,(Routine.seq_runs (Color.port 0) go run).mono
    (le_trans (by unfold Shadow.cost;omega) shadow_room) (by omega),
    ht.trans hu,(kept 2 (by decide)).trans rb,bb,fun j d e => (kept j e).trans (keep j d)⟩

def probe := fastSplitter.query shadowOracle

/-- A resident tree may be nonempty or joined. The query uses the original
bound lines and original cache payloads in the frame outside the tree. -/
theorem probe_runs {s : Color.State} {k tab} (live : LiveGraph x r h k tab) (m : z ∈ x.archive b)
    (part : Split s.heap k f) (cur : s.reg (Color.port 0) = z.handle)
    (left : s.reg (Color.port 4) = lineWord (facingLine z.lo))
    (right : s.reg (Color.port 5) = lineWord (facingLine z.hi))
    {old c : ProtectedColoring z.entries.length}
    (rep : fastSplitter.closed z.handle z.entries old z.splitterPhi z.storage)
    (shrink : old.Shrinks c) (checks : inspects (x.lane b) z c) :
    ∃ rest t q k, Split s.heap z.storage rest ∧
      probe.Runs s t k (rest.keys.card+fastSplitter.C*(1+z.entries.length)) ∧
      SplitterFast.Reply fastSplitter.closed z.entries c t rest q ∧
      k+rate_sp*q ≤ rate_sp*(z.splitterPhi+fastSplitter.C) := by
  obtain ⟨rest,sp,cache,loc,lines⟩ := separate_site live m part
  have o := site_oracle live.graph checks cache loc lines
  rw [← left,← right] at o
  rw [← cur] at rep
  obtain ⟨t,q,k,run,out,fee⟩ := fastSplitter.query_runs s _ old c _ _ rest shadowOracle
    coreOracleCost rep sp.eq sp.sep shrink o
  exact ⟨rest,t,q,k,sp,run,out,fee⟩

end DCH.Unified.Merger.DisjointCoreFront
