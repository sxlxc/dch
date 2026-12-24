module
public import DCH.Unified.Merger.SpineCore.Incident
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

variable {s : State} {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {τ : Params} {J : Inputs} {c : Columns} {a : Anchors} {lo hi : Loc} {d : Bool}

def readAnchors : Step 124 10 := .seq fetch
  (.seq (inspectOwner 4 6 7) (.seq (inspectOwner 5 8 9)
    (.seq (probe 1 10) (.seq (probe 2 12) (probe 3 14)))))

structure Packet (x : Data) (h : Heap) (lo v hi : Loc) (t : State) : Prop where
  left : t.reg 1 = .ptr lo.addr
  pivot : t.reg 2 = .ptr v.addr
  right : t.reg 3 = .ptr hi.addr
  owners : addressSet (t.reg 4) ∪ addressSet (t.reg 5) = (incidentOwners x v).image OwnerRec.addr
  west : Adjacent h (t.reg 4) (t.reg 6) (t.reg 7)
  east : Adjacent h (t.reg 5) (t.reg 8) (t.reg 9)
  low : Contacts x h lo (t.reg 10)
  mid : Contacts x h v (t.reg 12)
  high : Contacts x h hi (t.reg 14)

theorem decoded_of_live (live : LiveGraph x root base g tab) (ov : SpineOverlay x g h)
    (near : DisjointCoreFront.Neighbors x d a lo hi) : Decoded h lo a.pivot hi := by
  obtain ⟨pre,tail,span⟩ := near.span
  intro v m
  apply plain_tag live ov
  apply inAll (b:=d)
  simp at m
  rcases m with rfl|rfl|rfl <;> simp [span]

theorem readAnchorsView_exec (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (geo : Geometry τ J x h c) (near : DisjointCoreFront.Neighbors x d a lo hi)
    (plain : Decoded h lo a.pivot hi) (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr a.pivot.addr) :
    ∃ t, readAnchors.exec s = some t ∧ t.heap = s.heap ∧ t.reg 31 = s.reg 31 ∧
      Packet x h lo a.pivot hi t := by
  obtain ⟨pre,post,eq⟩ := near.span
  have ml : lo ∈ x.all := inAll (b:=d) (by simp [eq])
  have mv : a.pivot ∈ x.all := inAll (b:=d) (by simp [eq])
  have mr : hi ∈ x.all := inAll (b:=d) (by simp [eq])
  have own := live.owners _ mv
  obtain ⟨u,run,heap,nil,l,p,r,one,two,rootEq⟩ := fetch_exec live ov near sp ptr
  have part : Split u.heap h f := heap.symm ▸ sp
  have valid {j : Option ℕ} {b : Bool} (e : j.toFinset = (byContact x a.pivot b).image OwnerRec.addr) :
      ∀ k ∈ j, ∃ o ∈ owners x, o.addr = k := by
    intro k m
    obtain ⟨o,n,addr⟩ := Finset.mem_image.mp (e ▸ (Option.mem_toFinset.mpr m) :
      k ∈ (byContact x a.pivot b).image OwnerRec.addr)
    exact ⟨o,List.mem_toFinset.mp (Finset.mem_filter.mp n).1,addr⟩
  obtain ⟨v₁,v₂,west,w⟩ := inspect_exec (a:=6) (b:=7) geo part nil one (valid own.left) (by decide)
  let v := (u.put 6 v₁).put 7 v₂
  obtain ⟨y₁,y₂,east,e⟩ := inspect_exec (s:=v) (i:=5) (a:=8) (b:=9) geo part nil two
    (valid own.right) (by decide)
  let y := (v.put 8 y₁).put 9 y₂
  obtain ⟨z₁,low,zl⟩ := probe_exec (s:=y) (i:=1) (a:=10)
    live ov part nil ml (plain _ (by simp)) l (by decide) (by decide)
  let z := y.put 10 z₁
  obtain ⟨j₁,mid,jm⟩ := probe_exec (s:=z) (i:=2) (a:=12)
    live ov part nil mv (plain _ (by simp)) p (by decide) (by decide)
  let j := z.put 12 j₁
  obtain ⟨k₁,high,kh⟩ := probe_exec (s:=j) (i:=3) (a:=14)
    live ov part nil mr (plain _ (by simp)) r (by decide) (by decide)
  refine ⟨j.put 14 k₁,?_,heap,rootEq,⟨l,p,r,?_,w,e,zl,jm,kh⟩⟩
  · rw [readAnchors,Step.exec,run,Option.bind_some,Step.exec,west,Option.bind_some]
    change (Step.seq _ _).exec v = _
    rw [Step.exec,east,Option.bind_some]
    change (Step.seq _ _).exec y = _
    rw [Step.exec,low,Option.bind_some]
    change (Step.seq _ _).exec z = _
    rw [Step.exec,mid,Option.bind_some]
    exact high
  change addressSet (u.reg 4) ∪ addressSet (u.reg 5) = _
  rw [one,two,addressSet_opt,addressSet_opt,own.left,own.right,incidentOwners,Finset.image_union]

theorem readAnchors_exec (live : LiveGraph x root base g tab) (ov : SpineOverlay x g h)
    (geo : Geometry τ J x h c) (near : DisjointCoreFront.Neighbors x d a lo hi)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr a.pivot.addr) :
    ∃ t, readAnchors.exec s = some t ∧ t.heap = s.heap ∧ t.reg 31 = s.reg 31 ∧
      Packet x h lo a.pivot hi t :=
  readAnchorsView_exec live.view ov geo near (decoded_of_live live ov near) sp ptr

end Extract

end DCH.Unified.Merger.SpineCore
