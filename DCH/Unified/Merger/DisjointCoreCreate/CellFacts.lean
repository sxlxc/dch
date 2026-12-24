module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteFacts
public import DCH.Unified.Merger.DisjointCoreCreate.BuildOwners
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate
open TieBookWrapper (Split leftRead rightRead)
namespace Log

variable {x : Data} {I : Inputs} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {w : Word} {n : Option ℕ} {o : OwnerRec}

theorem cellFacts {gap : SymGap} {r : ℝ} (add : Cell.Added I x b gap f h ss z r)
    (head : SiteHead f (optPtr (firstId ss))) : Facts x b h z := by
  obtain ⟨a,c,_,_,win,ins⟩ := add.install
  obtain ⟨k,lay,fresh,rfl⟩ := ins.rows
  obtain ⟨g,j,sp,sep,dis,l,u⟩ := lay.split
  obtain ⟨part,away,apart⟩ := Archive.combine sp sep dis
  have end_ := exchange (z:=z) part head fresh
  have ent : z.entries = z.inner.map (Payload.entry r) := by
    rw [SiteData.entries,ins.keys,Payload.entries]
  refine ⟨readBound l win.low.mem (fun _ _ lk => end_.read (leftRead lk)),
    readBound u win.high.mem (fun _ _ lk => end_.read (rightRead away (leftRead lk))),
    ins.closed,by simp [ins.vacant],win.sub,?_,⟨r,ins.keys⟩,?_,
    fun _ _ lk => end_.read (rightRead away (rightRead apart lk)),lay.tree.reserve⟩
  · intro _
    obtain ⟨_,_,lo,_⟩ := l.rows
    obtain ⟨_,_,hi,_⟩ := u.rows
    rw [Slice,lo,hi];exact win.slice
  rw [ent];exact lay.tree.stored

theorem descriptor {v : BoundRec} {p q r : Loc} (desc : Bridge.Descriptor v p q r f)
    (sub : HeapSub f g) (mem : v.vertex ∈ x.all)
    (ends : ∀ l ∈ v.line, l.a ∈ x.all ∧ l.b ∈ x.all) : v.stored x g := by
  refine ⟨mem,sub _ _ desc.read,?_⟩
  intro l m
  obtain ⟨u,e,_,_,lk,_⟩ := desc.line
  obtain rfl := Option.some.inj (e.symm.trans m)
  obtain ⟨a,b⟩ := ends _ m
  obtain ⟨ha,hb,off⟩ := desc.noHit _ m
  exact ⟨a,b,sub _ _ lk,.inl ⟨off,by simp [ha]⟩,by simp [hb]⟩

theorem bridgeFacts (a : Linked x z f h ss)
    (head : SiteHead f (optPtr (firstId ss))) : Facts x b h z := by
  obtain ⟨o,u,v,p,add⟩ := a
  obtain ⟨g,k,l,r,sep,dis,fresh,_,_,out⟩ := add.rows
  have eq : Split (k ∪ (g ∪ f)) (k ∪ g) f :=
    ⟨Finmap.union_assoc.symm,rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp dis).2,sep⟩⟩
  have end_ := exchange (z:=z) eq head fresh
  have sub : HeapSub (k ∪ g) h := by
    rw [out.eq];exact fun _ _ lk => rightRead out.sep (end_.read lk)
  obtain ⟨cl,nil,keys,hdl,st,phi⟩ := add.closed
  obtain ⟨i,j,lo,hi,_,_,vl,vh,lb,ra,pt⟩ := p.lines
  refine ⟨descriptor l (fun _ _ lk => sub _ _ (rightRead (rows_disjoint_union_right.mp dis).1 lk))
    (vl.symm ▸ inAll pt.left.mem.1) ?_,
    descriptor r (fun _ _ lk => sub _ _ (leftRead lk)) (vh.symm ▸ inAll pt.right.mem.2) ?_,
    cl,?_,by simp [nil],by simp [p.owner],⟨0,by simp [keys,nil]⟩,?_,?_,
    by rw [add.emptyTree.2];exact Nat.zero_le _⟩
  · rw [lo];simp only [Option.mem_some_iff];rintro _ rfl
    exact ⟨inAll pt.right.mem.1,lb.symm ▸ inAll pt.right.mem.2⟩
  · rw [hi];simp only [Option.mem_some_iff];rintro _ rfl
    exact ⟨ra.symm ▸ inAll pt.left.mem.1,inAll pt.left.mem.2⟩
  · intro w e
    obtain rfl := Option.some.inj (p.owner.symm.trans e)
    exact ⟨out.read (Finmap.lookup_insert _),p⟩
  · refine ⟨?_,by simp [hdl],by simp [st],?_,by simp [hdl]⟩
    · exact .inl ⟨hdl,by simp [SiteData.entries,keys],phi,st⟩
    simp [Payload.Targets,st]
  simp [HeapSub,st]

theorem facts (a : Items I x b h ss) (m : z ∈ ss) : Facts x b h z := by
  obtain ⟨k,⟨_,_,head,_,entry⟩,read_⟩ := a _ m
  apply Facts.move (h:=k) _ read_
  rcases entry with c|⟨_,_,c⟩
  · exact bridgeFacts c head
  exact cellFacts c head

end Log
end DCH.Unified.Merger.DisjointCoreCreate
